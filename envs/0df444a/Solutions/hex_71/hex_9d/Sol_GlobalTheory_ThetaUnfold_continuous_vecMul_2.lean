-- Prove2me | solution 2 for GlobalTheory.ThetaUnfold.continuous_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:59.444774+00:00
-- url     : https://prove2.me/submissions/8ae7886e-92eb-4cd8-a81b-51a9c23ff8c3

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
open GlobalTheory.CuspRep
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
theorem solution (y : Fin a → Ad E) : Continuous fun g : GA E a => y ᵥ* g.val := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
