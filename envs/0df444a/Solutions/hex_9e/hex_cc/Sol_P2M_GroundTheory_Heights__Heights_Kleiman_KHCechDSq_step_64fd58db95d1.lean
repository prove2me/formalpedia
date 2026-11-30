-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_step_64fd58db95d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:12:29.735757+00:00
-- url     : https://prove2.me/submissions/44458a43-4d8b-4261-bced-c51012ca0e77

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_2c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_subset_005aefe31d4d
import Theorems.hex_9e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888
import Theorems.hex_6a.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_deg_rem_fc5cb4ec35c9
import Theorems.hex_6d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cellRes_comp_0bf28edce33f
import Theorems.hex_98.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17
import Theorems.hex_6a.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476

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
    (hp : p ∈ Finset.univ.sigma I) :
    (if (∀ l, (rem I p l).Nonempty) ∧ ∑ l, ((rem I p l).card - 1) = n + 1 then
        sg I p • KH.cellRes S M (rem I p) I (val S M (n + 1) (KH.cechD S ι M n φ) (rem I p)) else 0) =
      ∑ q ∈ Finset.univ.sigma I, pairTerm S M n φ I p q := by
  by_cases h : (∀ l, (rem I p l).Nonempty) ∧ ∑ l, ((rem I p l).card - 1) = n + 1
  · rw [if_pos h, val_cechD S M n φ _ h, map_sum, ← Finset.sum_zsmul, sigma_rem,
      ← Finset.sum_erase (Finset.univ.sigma I) (pairTerm_self S M n φ I hI hp)]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold pairTerm
    by_cases h' : (∀ l, (rem (rem I p) q l).Nonempty) ∧ ∑ l, ((rem (rem I p) q l).card - 1) = n
    · rw [if_pos h', if_pos h', map_zsmul, ← mul_zsmul,
        cellRes_comp S M (rem_subset _ q) (rem_subset _ p)]
    · rw [if_neg h', if_neg h', map_zero, zsmul_zero]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    unfold pairTerm
    rw [if_neg]
    intro h'
    have hne : ∀ l, (rem I p l).Nonempty := fun l => (h'.1 l).mono (rem_subset _ q l)
    exact h ⟨hne, deg_rem hI hp hne⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
