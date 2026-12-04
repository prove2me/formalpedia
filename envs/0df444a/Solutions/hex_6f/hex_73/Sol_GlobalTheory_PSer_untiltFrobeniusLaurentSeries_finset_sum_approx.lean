-- Prove2me | solution 1 for GlobalTheory.PSer.untiltFrobeniusLaurentSeries_finset_sum_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:25:33.782259+00:00
-- url     : https://prove2.me/submissions/a5c481e0-4ddc-4b97-9f38-01d3f4476ed1

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltAddEstimateLeStatement
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesRadiusSizeLawsStatement
import Definitions.hex_33.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesAddSubLeStatement
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLawsStatement
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLawsStatement
import Definitions.hex_3f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApprox
import Theorems.hex_42.hex_9a.Thm_GlobalTheory_PSer_untiltFrobeniusLaurentSeries_zero
import Theorems.hex_03.hex_73.Thm_GlobalTheory_PSer_norm_add_three_le
import Theorems.hex_0b.hex_a6.Thm_GlobalTheory_PSer_untiltFrobeniusLaurentSeries_nsmul_approx
import Theorems.hex_09.hex_2e.Thm_GlobalTheory_T_tiltUntiltToComplexPAdic_basic_laws
import Theorems.hex_8f.hex_4d.Thm_GlobalTheory_T_tiltUntilt_add_estimate_le
import Theorems.hex_5d.hex_f0.Thm_GlobalTheory_T_untiltFrobeniusLaurentSeries_add_sub_le
import Theorems.hex_70.hex_ef.Thm_GlobalTheory_T_untiltFrobeniusSeriesRadiusSize_laws
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer
namespace GlobalTheory.PSer
theorem _root_.solution (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ) {ι : Type*} [DecidableEq ι]
    (x : ι → Fl l) (n : ι → ℕ)
    (hh : 1 ≤ h) (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : ∀ a, ‖sh (x a)‖ ≤ r) (s : Finset ι) :
    ‖sh (∑ a ∈ s, n a • x a)‖ ≤ r ∧
      ‖lam h j (∑ a ∈ s, n a • x a) - ∑ a ∈ s, (n a : ℂ_[l]) * lam h j (x a)‖ ≤ ‖(l : ℂ_[l])‖ * gam l h j r := by
  have hC : 0 ≤ ‖(l : ℂ_[l])‖ * gam l h j r :=
    mul_nonneg (norm_nonneg _) (GlobalTheory.T.untiltFrobeniusSeriesRadiusSize_laws l h j r hh hr0 hr1).2.2.1
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, untiltFrobeniusLaurentSeries_zero, sub_zero, norm_zero, (GlobalTheory.T.tiltUntiltToComplexPAdic_basic_laws l).2.1]
    exact ⟨hr0, hC⟩
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hu1, hu2⟩ := untiltFrobeniusLaurentSeries_nsmul_approx l h j r (x a) hh hr0 hr1 (hx a) (n a)
    obtain ⟨hadd, hsh⟩ := GlobalTheory.T.tiltUntilt_add_estimate_le l r (n a • x a) (∑ b ∈ s, n b • x b) hu1 ih1
    refine ⟨hsh, ?_⟩
    have hl := GlobalTheory.T.untiltFrobeniusLaurentSeries_add_sub_le l h j r (n a • x a) (∑ b ∈ s, n b • x b) hh hr1 hu1 ih1
    have heq : lam h j (n a • x a + ∑ b ∈ s, n b • x b) -
        ((n a : ℂ_[l]) * lam h j (x a) + ∑ b ∈ s, (n b : ℂ_[l]) * lam h j (x b)) =
        (lam h j (n a • x a + ∑ b ∈ s, n b • x b) - lam h j (n a • x a) - lam h j (∑ b ∈ s, n b • x b)) +
        (lam h j (n a • x a) - (n a : ℂ_[l]) * lam h j (x a)) +
        (lam h j (∑ b ∈ s, n b • x b) - ∑ b ∈ s, (n b : ℂ_[l]) * lam h j (x b)) := by ring
    rw [heq]
    exact norm_add_three_le _ _ _ _ hl hu2 ih2
end GlobalTheory.PSer
