-- Prove2me | solution 2 for gpy_twistedWeight_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:53.561823+00:00
-- url     : https://prove2.me/submissions/53ef7226-d8ec-403e-94d1-a75781f19256

import Mathlib
open Classical
theorem solution {k : ℕ} (h : Fin k → ℕ) (i : Fin k) (hd he : Prop) [Decidable hd] [Decidable he] :
    ((∏ p ∈ (1 : ℕ).primeFactors, ((((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun ab =>
    (ab.1.isSome ↔ hd) ∧ (ab.2.isSome ↔ he) ∧
    (∀ j j', (ab.1 = some j ∨ ab.2 = some j) →
      (ab.1 = some j' ∨ ab.2 = some j') → h j ≡ h j' [MOD p]) ∧
    (∀ j, (ab.1 = some j ∨ ab.2 = some j) → ¬ h i ≡ h j [MOD p])))).card : ℝ)) / ((Nat.totient 1 : ℕ) : ℝ)) = 1 := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
