-- Prove2me | solution 1 for GlobalTheory.T.closed_point_specialization_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:03.378007+00:00
-- url     : https://prove2.me/submissions/7c9ae5c8-a942-41b3-8cc6-7274dba02cc6

import Mathlib
import Definitions.hex_09.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurve
import Mathlib
import Definitions.hex_8f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurveStatement
import Theorems.hex_21.hex_39.Thm_GlobalTheory_CurveThrough_exists_curve_through_closedPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (κ : Type) [Field κ] (V : Scheme.{0}) [IsIntegral V] (q : V ⟶ Spec (CommRingCat.of κ)) [LocallyOfFiniteType q]
    (x : V) (U : V.Opens), IsClosed ({x} : Set V) → (∃ v, v ∈ U) → x ∉ U →
    ∃ y : V, y ∈ U ∧ y ⤳ x ∧ topologicalKrullDim (closure ({y} : Set V)) = 1 := by
  first | exact @GlobalTheory.CurveThrough.exists_curve_through_closedPoint | exact GlobalTheory.CurveThrough.exists_curve_through_closedPoint | (intros; apply GlobalTheory.CurveThrough.exists_curve_through_closedPoint <;> assumption)
end _root_.GlobalTheory.T
