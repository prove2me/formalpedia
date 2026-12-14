-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_ObjectsHeight_continuous_formNorm_9c335fffca42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:08.364636+00:00
-- url     : https://prove2.me/submissions/71b1de8b-b24b-4427-a723-ce0504a8fc5c

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_34.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_GaussNormEqCoeffGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory NumberField Matrix ProbabilityTheory
noncomputable section
open GroundTheory.Heights₂.Heights.ObjectsHeight
variable {n : ℕ}
variable {k : ℕ}
theorem solution (S : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (IndefiniteRowSideFullHecke.ArithBezout.formNorm S) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold IndefiniteRowSideFullHecke.ArithBezout.formNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
