-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_deg_rem_fc5cb4ec35c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:18.180285+00:00
-- url     : https://prove2.me/submissions/3cd33c31-38a4-48d5-ad9b-26c8a1e2138e

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_9e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888
import Theorems.hex_f4.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_deg_add_card_d5b8bbca248f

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
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution {I : ∀ k, Finset (ι k)} {m : ℕ} (hI : (∀ l, (I l).Nonempty) ∧ ∑ l, ((I l).card - 1) = m + 1)
    {p : Σ k, ι k} (hp : p ∈ Finset.univ.sigma I) (hne : ∀ l, (rem I p l).Nonempty) :
    ∑ l, ((rem I p l).card - 1) = m := by
  have h1 := deg_add_card (rem I p) hne
  have h2 := deg_add_card I hI.1
  rw [sigma_rem, Finset.card_erase_of_mem hp] at h1
  have := hI.2
  omega
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
