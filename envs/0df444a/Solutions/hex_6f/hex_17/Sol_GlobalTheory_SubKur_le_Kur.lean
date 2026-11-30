-- Prove2me | solution 1 for GlobalTheory.SubKur.le_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:05.53426+00:00
-- url     : https://prove2.me/submissions/dc684557-845c-4b15-9995-8278f413f569

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_b4.hex_5f.Thm_GlobalTheory_SubKur_norm_l_lt_one
import Theorems.hex_b8.hex_ad.Thm_GlobalTheory_SubKur_closure_res
import Theorems.hex_87.hex_cc.Thm_GlobalTheory_SubKur_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
open GlobalTheory.SubKur
namespace GlobalTheory.SubKur
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (F : Subfield ℂ_[l]) (N : ℕ), 0 < N → (∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ ‖(l : ℂ_[l])‖) →
    (∀ x ∈ F, ‖x‖ ≤ 1 → ‖x ^ (l ^ N) - x‖ < 1) → F ≤ MaximalUnramifiedExtension l := by
  intro l _ F N hN h1 h2
  have hG := closure_res F N h1 h2
  have hGc := F.isClosed_topologicalClosure
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := norm_l_lt_one
  have hKc : IsClosed (MaximalUnramifiedExtension l : Set ℂ_[l]) := Subfield.isClosed_topologicalClosure _
  have hint : ∀ x ∈ F, ‖x‖ ≤ 1 → x ∈ MaximalUnramifiedExtension l := by
    intro x hx hx1
    have hxG : x ∈ F.topologicalClosure := F.le_topologicalClosure hx
    rw [← SetLike.mem_coe, ← hKc.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hl1
    obtain ⟨s, hsK, hs⟩ := approx hN _ hGc hG k x hxG hx1
    exact ⟨s, hsK, by rw [dist_eq_norm]; exact hs.trans_lt hk⟩
  intro x hx
  by_cases hx1 : ‖x‖ ≤ 1
  · exact hint x hx hx1
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
    have hi : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hx1))
    have := (MaximalUnramifiedExtension l).inv_mem (hint x⁻¹ (F.inv_mem hx) hi)
    rwa [inv_inv] at this
end GlobalTheory.SubKur
