-- Prove2me | solution 1 for GlobalTheory.Published.CoefficientsCuspidal.herm_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:09.086468+00:00
-- url     : https://prove2.me/submissions/b3990e03-bd21-483c-90c6-d6d7bcbe8f9e

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.CoefficientsCuspidal
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published.CoefficientsCuspidal
theorem _root_.solution (g : UJ ε) (a b : Fin n → ℂ) :
    herm (Jm ε) (umat g *ᵥ a) (umat g *ᵥ b) = herm (Jm ε) a b := by
  have hg : (umat g)ᴴ * Jm ε * umat g = Jm ε := g.2
  unfold herm
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hg]
end GlobalTheory.Published.CoefficientsCuspidal
