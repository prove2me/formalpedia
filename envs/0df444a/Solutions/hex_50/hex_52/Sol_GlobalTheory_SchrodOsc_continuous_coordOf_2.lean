-- Prove2me | solution 2 for GlobalTheory.SchrodOsc.continuous_coordOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:54.809924+00:00
-- url     : https://prove2.me/submissions/07726141-93ee-4805-82ba-4f237b286f0d

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_65.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOsc
import Definitions.hex_9a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodingerOper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil Matrix
noncomputable section
open GlobalTheory GlobalTheory.SchrodOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
theorem solution : Continuous (coordOf (ι := ι) (P := P) (Q := Q) (R := R) (S := S)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
