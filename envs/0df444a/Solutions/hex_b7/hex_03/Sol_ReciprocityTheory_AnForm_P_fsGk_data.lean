-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.fsGk_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:21.554663+00:00
-- url     : https://prove2.me/submissions/1256585d-2e41-4d51-ad74-8e2cad9d65f8

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_03.hex_9d.Thm_ReciprocityTheory_AnForm_M_hasDerivAt_fubiniStudyProfile
import Theorems.hex_49.hex_ea.Thm_ReciprocityTheory_AnForm_M_hasDerivAt_fubiniStudyProfileInv
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (k : Fin 2) {q : ℝ} (hq : 0 ≤ q) (hk : k = 1 → 0 < q) :
    ∃ (G' : ℝ → ℝ) (G'' : ℝ), (∀ᶠ t in 𝓝 q, HasDerivAt (fsGk k) (G' t) t) ∧
      HasDerivAt G' G'' q ∧ q * G'' + G' q = 1 / (2 * (1 + q) ^ 2) := by
  rcases finset_fin_two_eq_cases k with rfl | rfl
  · rw [fsGk_zero]
    have h1 : (1 : ℝ) + q ≠ 0 := by linarith
    refine ⟨fun t => (1 / 2) * (1 + t)⁻¹, (1 / 2) * (-1 / (1 + q) ^ 2), ?_, ?_, ?_⟩
    · exact (eventually_gt_nhds (by linarith : (-1 : ℝ) < q)).mono fun t ht => hasDerivAt_fubiniStudyProfile ht
    · exact (((hasDerivAt_id' q).const_add 1).inv h1).const_mul (1 / 2)
    · field_simp
      ring
  · rw [fsGk_one]
    have hq1 := hk rfl
    have h1 : q * (q + 1) ≠ 0 := by positivity
    refine ⟨fun t => -(1 / 2) * (t * (t + 1))⁻¹,
      -(1 / 2) * (-(1 * (q + 1) + q * 1) / (q * (q + 1)) ^ 2), ?_, ?_, ?_⟩
    · exact (eventually_gt_nhds hq1).mono fun t ht => hasDerivAt_fubiniStudyProfileInv ht
    · exact (((hasDerivAt_id' q).mul ((hasDerivAt_id' q).add_const 1)).inv h1).const_mul (-(1 / 2))
    · have h2 : q + 1 ≠ 0 := by positivity
      have h3 : q ≠ 0 := hq1.ne'
      field_simp
      ring
end ReciprocityTheory.AnForm.P
