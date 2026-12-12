-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_nonneg_of_allNonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:12:00.881686+00:00
-- url     : https://prove2.me/submissions/5ce7b2f0-71ea-489e-9c46-d22c12c6c738

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_f5.hex_a6.Thm_Immanant2QuotientRG_nonneg_of_isNonnegInt

open Immanant2QuotientRG

theorem solution (p : List Int) (hp : allNonneg p = true) (t : Nat) :
    0 ≤ evalPoly p (t : Int) := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    simp only [allNonneg, Bool.and_eq_true] at hp
    simp only [evalPoly]
    have hc : 0 ≤ c := nonneg_of_isNonnegInt c hp.1
    have hcs := ih hp.2
    have hprod : 0 ≤ (t : Int) * evalPoly cs (t : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg t) hcs
    exact Int.add_nonneg hc hprod
