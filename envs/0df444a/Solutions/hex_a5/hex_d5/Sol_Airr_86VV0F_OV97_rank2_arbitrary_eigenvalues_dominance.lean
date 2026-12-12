-- Prove2me | solution 1 for Airr_86VV0F.OV97.rank2_arbitrary_eigenvalues_dominance
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:01:35.02409+00:00
-- url     : https://prove2.me/submissions/4eb32306-b0bf-4456-ac62-2cfb637196ea

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution
    (α β K4P Usum Vsum : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hK : 0 ≤ K4P)
    (hU : 2 * K4P ≤ Usum) (hV : 2 * K4P ≤ Vsum) :
    2 * (α + β) * (α * α * (β * β) * K4P) ≤
      α * α * α * (β * β) * Usum + β * β * β * (α * α) * Vsum := by
  have ha2 := Int.mul_nonneg hα hα
  have hb2 := Int.mul_nonneg hβ hβ
  have hu := Int.mul_le_mul_of_nonneg_left hU
    (Int.mul_nonneg (Int.mul_nonneg ha2 hα) hb2)
  have hv := Int.mul_le_mul_of_nonneg_left hV
    (Int.mul_nonneg (Int.mul_nonneg hb2 hβ) ha2)
  calc
    _ = α * α * α * (β * β) * (2 * K4P) + β * β * β * (α * α) * (2 * K4P) := by grind
    _ ≤ _ := Int.add_le_add hu hv
