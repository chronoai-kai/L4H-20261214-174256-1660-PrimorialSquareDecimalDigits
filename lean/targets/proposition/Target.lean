import Mathlib

noncomputable def campbell (n : ℕ) : ℕ :=
  ((Finset.range n).prod (Nat.nth Nat.Prime)) ^ 2 + 1

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, (3 ≤ n → campbell n % 1000 = 101 ∨ campbell n % 1000 = 901) ∧
    (campbell n / 1000) % 2 = 0
