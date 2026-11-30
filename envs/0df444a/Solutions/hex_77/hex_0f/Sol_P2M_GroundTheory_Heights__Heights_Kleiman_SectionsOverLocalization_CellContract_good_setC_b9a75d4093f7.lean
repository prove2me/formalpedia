-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_setC_b9a75d4093f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:37:22.091254+00:00
-- url     : https://prove2.me/submissions/97745eaa-9708-45f1-a6f0-e6fd3c59573c

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
omit [Fintype K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {I : ∀ k, Finset (ι k)} (hI : Good y I) (T : Finset K) :
    Good y (setC c T I) := by
  refine ⟨fun l => ?_, fun l j hj => ?_⟩
  · by_cases hl : l ∈ T
    · rw [setC_apply_mem hl]; exact Finset.singleton_nonempty _
    · rw [setC_apply_not_mem hl]; exact hI.1 l
  · by_cases hl : l ∈ T
    · rw [setC_apply_mem hl, Finset.mem_singleton] at hj; subst hj; exact hc l
    · rw [setC_apply_not_mem hl] at hj; exact hI.2 l j hj
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
