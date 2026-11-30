-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.T4.prS_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:21.748794+00:00
-- url     : https://prove2.me/submissions/d840c190-ca0d-4863-a276-a72f46b775af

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
namespace UpperTheory.ConvolutionTheory.T4
theorem _root_.solution (q : G →* Gi) (p : ∀ v, G →* Gv v) (S : Finset V) (g : G) :
    prS q p S g = (q g, fun v : S => p v g) := rfl
end UpperTheory.ConvolutionTheory.T4
