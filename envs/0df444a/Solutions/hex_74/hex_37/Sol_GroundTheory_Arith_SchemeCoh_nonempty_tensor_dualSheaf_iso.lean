-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.nonempty_tensor_dualSheaf_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:58.679245+00:00
-- url     : https://prove2.me/submissions/0d82dce1-6603-461f-bbe9-356796c859ed

import Mathlib
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Definitions.hex_27.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
import Theorems.hex_76.hex_41.Thm_GroundTheory_Arith_SchemeCoh_nonempty_iso_of_weilDivisorToPic
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual
import Theorems.hex_83.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_tensor
import Theorems.hex_18.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_dualSheaf
import Theorems.hex_2c.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_mk_iff
import Theorems.hex_26.hex_76.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_tensor
import Theorems.hex_55.hex_4b.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_divisorSheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology Module MonoidalCategory
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField]
omit [IsProper (X ↘ Spec (.of k))] [IsFunctionField k X.functionField]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D : WeilDivisor X) {L : X.Modules}
    (hL : IsInvertibleSheaf L) {E : WeilDivisor X} (e : L ≅ divisorSheaf E) :
    Nonempty (divisorSheaf D ⊗ dualSheaf L ≅ divisorSheaf (D - E)) := by
  refine nonempty_iso_of_weilDivisorToPic ((isInvertibleSheaf_divisorSheaf D).tensor hL.dual) ?_
  have hLE : Pic.mk L hL = Pic.mk (divisorSheaf E) (isInvertibleSheaf_divisorSheaf E) :=
    (Pic.mk_eq_mk_iff _ _).mpr ⟨e⟩
  rw [Pic.mk_tensor (isInvertibleSheaf_divisorSheaf D) hL.dual, Pic.mk_dualSheaf hL, hLE, map_sub,
    weilDivisorToPic_apply, weilDivisorToPic_apply, ofMul_mul, ofMul_inv, sub_eq_add_neg]
end GroundTheory.Arith.SchemeCoh
