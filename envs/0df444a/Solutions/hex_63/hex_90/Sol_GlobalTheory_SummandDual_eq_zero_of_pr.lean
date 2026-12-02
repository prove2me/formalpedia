-- Prove2me | solution 1 for GlobalTheory.SummandDual.eq_zero_of_pr
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:46.848236+00:00
-- url     : https://prove2.me/submissions/4aeacfad-e24e-4a21-8640-b31eb169c60f

import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestriction
set_option autoImplicit false
open GlobalTheory.SummandDual
variable {LL : Type} [Field LL] {a n : ℕ}
theorem solution (u' : Fin a → Fin n → LL) (h : ∀ u, pr LL a n u u' = 0) : u' = 0 := by

  classical
  ext b i
  change u' b i = 0
  have hi := h (fun (c : Fin a) (j : Fin n) => if c = b then if j = i then (1 : LL) else 0 else 0)
  simpa [pr, dotProduct, ite_mul, Finset.sum_ite_irrel] using hi
