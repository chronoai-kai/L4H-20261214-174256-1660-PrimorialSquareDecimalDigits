import Mathlib
import Target

private theorem PrimorialDigits.tail_prime (j : ℕ) : (Nat.nth Nat.Prime (3+j)).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem PrimorialDigits.tail_gt_five (j : ℕ) : 5 < Nat.nth Nat.Prime (3+j) := by
  rw [← Nat.nth_prime_two_eq_five]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem PrimorialDigits.not_dvd_tail (m p : ℕ) (hp : p.Prime) (hle : p ≤ 5) :
    ¬p ∣ (Finset.range m).prod (fun j => Nat.nth Nat.Prime (3+j)) := by
  induction m with
  | zero => simpa using hp.not_dvd_one
  | succ m ih =>
    rw [Finset.prod_range_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ih h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (PrimorialDigits.tail_prime m)).1 h
      have hgt := PrimorialDigits.tail_gt_five m
      omega

private theorem PrimorialDigits.residue (a : ℕ) (h₂ : ¬2 ∣ a) (h₅ : ¬5 ∣ a) :
    a ^ 2 % 20 = 1 ∨ a ^ 2 % 20 = 9 := by
  rw [Nat.pow_mod]
  let r := a % 20
  have hr : r < 20 := Nat.mod_lt _ (by decide)
  have hnr₂ : ¬2 ∣ r := by
    dsimp [r]
    omega
  have hnr₅ : ¬5 ∣ r := by
    dsimp [r]
    omega
  change r ^ 2 % 20 = 1 ∨ r ^ 2 % 20 = 9
  interval_cases r <;> norm_num at *

private theorem PrimorialDigits.big (n : ℕ) :
    campbell (3+n) % 2000 = 101 ∨ campbell (3+n) % 2000 = 901 := by
  let tail := (Finset.range n).prod (fun j => Nat.nth Nat.Prime (3+j))
  let a := 3 * tail
  have h₂ : ¬2 ∣ a := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · norm_num at h
    · exact PrimorialDigits.not_dvd_tail n 2 Nat.prime_two (by decide) h
  have h₅ : ¬5 ∣ a := by
    intro h
    rcases Nat.prime_five.dvd_mul.mp h with h | h
    · norm_num at h
    · exact PrimorialDigits.not_dvd_tail n 5 Nat.prime_five (by decide) h
  have h3 : (Finset.range 3).prod (Nat.nth Nat.Prime) = 30 := by
    simp [Finset.prod_range_succ]
  have hprod : (Finset.range (3+n)).prod (Nat.nth Nat.Prime) = 10 * a := by
    rw [Finset.prod_range_add, h3]
    dsimp [a, tail]
    simp only [Nat.add_comm 3]
    ring
  have hval : campbell (3+n) = 100 * (a ^ 2) + 1 := by
    unfold campbell
    rw [hprod]
    ring
  have hmod : (100 * (a ^ 2) + 1) % 2000 = 100 * (a ^ 2 % 20) + 1 := by
    have ht := Nat.mod_add_div (a ^ 2) 20
    have hb := Nat.mod_lt (a ^ 2) (by decide : 0 < 20)
    omega
  rw [hval, hmod]
  rcases PrimorialDigits.residue a h₂ h₅ with h | h <;> simp [h]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases hn : 3 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 3 + m := ⟨n-3, by omega⟩
    rcases PrimorialDigits.big m with h | h <;> omega
  · interval_cases n <;> norm_num [campbell, Finset.prod_range_succ]
