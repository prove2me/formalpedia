-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.SA.dom_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:11.274165+00:00
-- url     : https://prove2.me/submissions/34774024-4cc2-4acf-be93-e62d4a4ac800

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_7c.hex_18.Thm_CompanionTheory_RgExh_Dec_L_SA_absorb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {M ι : Type*} (G : ι → (M → ℂ))
namespace CompanionTheory.RgExh.Dec.L.SA
theorem _root_.solution {β : Type*} (L R : β → M)
    (hG : ∀ p, ∃ (T : Finset ι) (Cf : ℝ), ∀ b, ‖G p (L b)‖ ^ 2 ≤ Cf * ∑ q ∈ T, ‖G q (R b)‖ ^ 2) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ∃ (T : Finset (M → ℂ)) (Cf : ℝ),
      (∀ h ∈ T, h ∈ Submodule.span ℂ (Set.range G)) ∧ ∀ b, ‖f (L b)‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (R b)‖ ^ 2 := by
  classical
  set S := Submodule.span ℂ (Set.range G)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨T, Cf, hT⟩ := hG p
    obtain ⟨T', hT'S, hT'⟩ := absorb S T G (fun q _ => Submodule.subset_span ⟨q, rfl⟩) 2 (by norm_num)
    refine ⟨T', max Cf 0, hT'S, fun b => ?_⟩
    have h0 : 0 ≤ ∑ q ∈ T, ‖G q (R b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    calc ‖G p (L b)‖ ^ 2 ≤ Cf * ∑ q ∈ T, ‖G q (R b)‖ ^ 2 := hT b
      _ ≤ max Cf 0 * ∑ q ∈ T, ‖G q (R b)‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max Cf 0 * ∑ h ∈ T', ‖h (R b)‖ ^ 2 := mul_le_mul_of_nonneg_left (hT' _) (le_max_right _ _)
  | zero => exact ⟨∅, 0, by simp, fun b => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨T₁, C₁, h₁S, h₁⟩ := hx
    obtain ⟨T₂, C₂, h₂S, h₂⟩ := hy
    set c : ℝ := Real.sqrt (2 * max (max C₁ C₂) 0)
    have hc2 : c ^ 2 = 2 * max (max C₁ C₂) 0 := Real.sq_sqrt (by positivity)
    obtain ⟨T, hTS, hT⟩ := absorb S (T₁.disjSum T₂) (fun s => (c : ℂ) • Sum.elim id id s)
      (fun s hs => by
        rcases s with s | s
        · exact S.smul_mem _ (h₁S s (Finset.inl_mem_disjSum.mp hs))
        · exact S.smul_mem _ (h₂S s (Finset.inr_mem_disjSum.mp hs))) 2 (by norm_num)
    refine ⟨T, 1, hTS, fun b => ?_⟩
    have e1 := h₁ b
    have e2 := h₂ b
    have s1 : 0 ≤ ∑ h ∈ T₁, ‖h (R b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have s2 : 0 ≤ ∑ h ∈ T₂, ‖h (R b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hK := hT (R b)
    rw [Finset.sum_disjSum] at hK
    simp only [Sum.elim_inl, Sum.elim_inr, id, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hc2, ← Finset.mul_sum] at hK
    have hm : ‖x (L b) + y (L b)‖ ^ 2 ≤ 2 * ‖x (L b)‖ ^ 2 + 2 * ‖y (L b)‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x (L b)) (y (L b))) 2
      nlinarith [sq_nonneg (‖x (L b)‖ - ‖y (L b)‖)]
    have q1 : ‖x (L b)‖ ^ 2 ≤ max (max C₁ C₂) 0 * ∑ h ∈ T₁, ‖h (R b)‖ ^ 2 :=
      e1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) s1)
    have q2 : ‖y (L b)‖ ^ 2 ≤ max (max C₁ C₂) 0 * ∑ h ∈ T₂, ‖h (R b)‖ ^ 2 :=
      e2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) s2)
    show ‖x (L b) + y (L b)‖ ^ 2 ≤ 1 * ∑ h ∈ T, ‖h (R b)‖ ^ 2
    nlinarith
  | smul a x _ hx =>
    obtain ⟨T₁, C₁, h₁S, h₁⟩ := hx
    refine ⟨T₁, ‖a‖ ^ 2 * C₁, h₁S, fun b => ?_⟩
    show ‖a * x (L b)‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ b) (by positivity)
end CompanionTheory.RgExh.Dec.L.SA
