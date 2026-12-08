-- Prove2me | solution 3 for GlobalTheory.SchrodOsc.continuous_coordOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:49.542564+00:00
-- url     : https://prove2.me/submissions/18de1387-dea4-4a51-8535-dc2aa9f1c000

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
