-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_mem_minimalPrimes_iff_fb915f0c60c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:31:24.973311+00:00
-- url     : https://prove2.me/submissions/bbf6a7db-e066-4d2e-ba20-cd90b9131dac

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
theorem _root_.solution {I₁ I₂ W : Ideal R}
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≤ W → (I₁ ≤ Q ↔ I₂ ≤ Q)) :
    W ∈ I₁.minimalPrimes ↔ W ∈ I₂.minimalPrimes := by
  have key : ∀ {I₁ I₂ : Ideal R}, (∀ Q : Ideal R, Q.IsPrime → Q ≤ W → (I₁ ≤ Q ↔ I₂ ≤ Q)) →
      W ∈ I₁.minimalPrimes → W ∈ I₂.minimalPrimes := by
    intro I₁ I₂ h hW
    refine ⟨⟨hW.1.1, (h W hW.1.1 le_rfl).1 hW.1.2⟩, fun Q hQ hQW => hW.2 ⟨hQ.1, (h Q hQ.1 hQW).2 hQ.2⟩ hQW⟩
  exact ⟨key h, key fun Q hQ hQW => (h Q hQ hQW).symm⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
