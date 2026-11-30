-- Prove2me | solution 1 for ThreeSum.TernaryWeightedPhysicalSources.histogram_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:58:54.33658+00:00
-- url     : https://prove2.me/submissions/f8c85dfb-923c-45bc-8d7c-e9e8f39fa790

import Definitions.hex_24.hex_32.Def_Submission_ThreeSum_TernaryPhysicalSources
import Definitions.hex_f7.hex_d4.Def_Submission_ThreeSum_LightTernaryWeightedHistogram
import Definitions.hex_c0.hex_29.Def_Submission_ThreeSum_TernaryWeightedPhysicalSources
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryWeightedPhysicalSources
open Finset TernaryJointType TernaryBank TernaryConvolution
open scoped BigOperators
variable {ι κ : Type*}
namespace ThreeSum.TernaryWeightedPhysicalSources
theorem _root_.solution {N h : ℕ} (S : Finset ι)
    (word : ι → TritWord N) (weight : ι → ℤ)
    (hrank : ∀ i ∈ S, rank (word i)=h) :
    ∀ A, histogram S word weight A≠0 → rank A=h := by
  classical
  intro A hA
  by_contra hneq
  apply hA
  unfold histogram
  apply sum_eq_zero
  intro i hi
  have hn : word i≠A := by
    intro he
    exact hneq (by rw [← he]; exact hrank i hi)
  simp [hn]
end ThreeSum.TernaryWeightedPhysicalSources
