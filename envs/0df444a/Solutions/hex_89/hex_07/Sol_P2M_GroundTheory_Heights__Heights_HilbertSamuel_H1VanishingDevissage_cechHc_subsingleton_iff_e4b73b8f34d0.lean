-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:40:58.700121+00:00
-- url     : https://prove2.me/submissions/02163f39-f5a6-46a2-91b9-55f9cde5e3b6

import Mathlib
import Definitions.hex_24.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsTail
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_9c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_H1VanishGeneratedOfLocalizedSubsingleton
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage
theorem _root_.solution (𝓜 : (K → ℤ) → Submodule S M) (c : K → ℤ) (n : ℕ) :
    Subsingleton (KH.cechHc ι 𝓜 c n) ↔ KH.cechZc ι 𝓜 c n ≤ KH.cechBc ι 𝓜 c n := by
  show Subsingleton (_ ⧸ _) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
end GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage
