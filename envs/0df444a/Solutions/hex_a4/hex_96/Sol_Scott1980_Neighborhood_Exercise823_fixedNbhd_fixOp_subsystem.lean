-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise823.fixedNbhd_fixOp_subsystem
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:00.753549+00:00
-- url     : https://prove2.me/submissions/82336a5e-5ca9-4d37-a955-37f988c74679

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Theorems.hex_6a.hex_10.Thm_Scott1980_Neighborhood_Exercise823_isFinitaryProjection_fixOp
import Theorems.hex_0a.hex_44.Thm_Scott1980_Neighborhood_isFinitaryProjection_le_iff_fixedNbhd_subsystem
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem solution (t : ApproximableMap (funSpace E E) (funSpace E E))
    (ht : ∀ a, IsFinitaryProjection a → IsFinitaryProjection (tOp t a))
    {a : ApproximableMap E E} (ha : IsFinitaryProjection a) (hpre : tOp t a ≤ a) :
    fixedNbhd (fixOp t) ◁ fixedNbhd a := by
  have hfix : IsFinitaryProjection (fixOp t) := isFinitaryProjection_fixOp t ht
  rw [← isFinitaryProjection_le_iff_fixedNbhd_subsystem hfix ha]
  have hle : t.toElementMap (toFilter a) ≤ toFilter a := by
    have h1 : funSpaceEquiv E E (t.toElementMap (toFilter a)) ≤ funSpaceEquiv E E (toFilter a) := by
      rw [funSpaceEquiv_apply, show funSpaceEquiv E E (toFilter a) = a from
        (funSpaceEquiv E E).apply_symm_apply a]
      exact hpre
    exact (funSpaceEquiv E E).map_rel_iff.mp h1
  rw [← (funSpaceEquiv E E).apply_symm_apply a]
  exact (funSpaceEquiv E E).monotone (fixElement_le_of_toElementMap_le t hle)
