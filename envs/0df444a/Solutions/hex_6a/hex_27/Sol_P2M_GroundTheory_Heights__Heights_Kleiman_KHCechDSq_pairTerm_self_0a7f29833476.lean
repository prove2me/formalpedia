-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:58.652405+00:00
-- url     : https://prove2.me/submissions/3f061755-c389-4c8a-8bb2-25000e516ec1

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_c7.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_self_3ec2855c715c
import Theorems.hex_6a.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_deg_rem_fc5cb4ec35c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (n : ℕ) (φ : KH.CechC S ι M n) (I : ∀ k, Finset (ι k))
    (hI : (∀ l, (I l).Nonempty) ∧ ∑ l, ((I l).card - 1) = n + 1 + 1) {p : Σ k, ι k}
    (hp : p ∈ Finset.univ.sigma I) : pairTerm S M n φ I p p = 0 := by
  unfold pairTerm
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [rem_self] at h1 h2
  have := deg_rem hI hp h1
  omega
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
