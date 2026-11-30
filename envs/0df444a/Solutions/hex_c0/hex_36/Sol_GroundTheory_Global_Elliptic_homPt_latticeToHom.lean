-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.homPt_latticeToHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:05.364321+00:00
-- url     : https://prove2.me/submissions/aa2c85e2-ea3d-42f5-ac2d-7e930412b5da

import Mathlib
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_13.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicConverse
import Theorems.hex_88.hex_bc.Thm_GroundTheory_Global_Elliptic_ellEval_comp_translate
import Theorems.hex_72.hex_15.Thm_GroundTheory_Global_Elliptic_affinePoint_add_constMap
import Theorems.hex_37.hex_f0.Thm_GroundTheory_Global_Elliptic_latticeToHom_of_eq_zero
import Theorems.hex_18.hex_51.Thm_GroundTheory_Global_Elliptic_latticeToHom_of_ne_zero
import Theorems.hex_51.hex_64.Thm_GroundTheory_Global_Elliptic_map_affineComp_affinePoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L₁ L₂ : PeriodPair}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (α : latticeHom L₁ L₂) (z : ℂ) :
    homPt (latticeToHom α) (toPoint L₁ z) = toPoint L₂ (α * z) := by
  by_cases h0 : (α : ℂ) = 0
  · rw [latticeToHom_of_eq_zero α h0, homPt_zero, AddMonoidHom.zero_apply, h0, zero_mul,
      toPoint_zero]
  apply homPt_eq_of
  apply Point.map_injective (ellEval L₁)
  rw [Point.map_map, ellEval_comp_translate, ← Point.map_map, latticeToHom_of_ne_zero α h0,
    map_ellEval_isogPt, map_affineComp_affinePoint, map_add, map_ellEval_isogPt, map_constMap,
    affinePoint_add_constMap]
  exact affinePoint_congr L₂ _ _ (by ring) (by ring)
end GroundTheory.Global.Elliptic
