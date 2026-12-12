-- Prove2me | solution 2 for Airr_86VV0F.OV97.rank2_arbitrary_eigenvalues_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:42:23.790914+00:00
-- url     : https://prove2.me/submissions/7d589914-ab0d-4c42-83c7-28c20ee39b38

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_10.hex_00.Thm_Airr_86VV0F_OV97_repeated_eigenvalue_c2_dominance

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution
    (α β K4P Usum Vsum : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hK : 0 ≤ K4P)
    (hU : 2 * K4P ≤ Usum) (hV : 2 * K4P ≤ Vsum) :
    2 * (α + β) * (α * α * (β * β) * K4P) ≤
      α * α * α * (β * β) * Usum + β * β * β * (α * α) * Vsum := by
  have h := (repeated_eigenvalue_c2_dominance α β 0 K4P 0 Usum Vsum hα hβ (by decide) hK (by decide) hU hV).1
  simp only [Int.sub_zero, Int.add_zero, Int.mul_zero, Int.zero_mul] at h
  exact h
