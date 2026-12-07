-- Prove2me | solution 2 for UpperTheory.ConvolutionTheory.T4.prS_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:57.857138+00:00
-- url     : https://prove2.me/submissions/dfe0adfa-b3ef-46db-af10-7e8a36a874e4

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Filter UpperTheory.ConvolutionTheory.G
open scoped ENNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T4
variable {V G Gi : Type} {Gv : V → Type} [Group G] [Group Gi] [∀ v, Group (Gv v)]
theorem solution (q : G →* Gi) (p : ∀ v, G →* Gv v) (S : Finset V) (g : G) :
    prS q p S g = (q g, fun v : S => p v g) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
