-- Prove2me | solution 1 for GlobalTheory.JetPoint.closureIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:56:35.620422+00:00
-- url     : https://prove2.me/submissions/dc8fcd1c-9f77-4adc-8dcc-e80696ae3a4f

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_JetPoint_jetMap_eq_sum
import Theorems.hex_48.hex_08.Thm_GlobalTheory_JetPoint_sum_ptTable
import Theorems.hex_c8.hex_dc.Thm_GlobalTheory_JetPoint_jetMap_mem
import Theorems.hex_c5.hex_9f.Thm_GlobalTheory_JetPoint_coe_jetOp
import Theorems.hex_3e.hex_b6.Thm_GlobalTheory_JetPoint_detShift_eq
import Theorems.hex_c9.hex_41.Thm_GlobalTheory_JetPoint_map_blockAct
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_JetPoint_point_int
import Theorems.hex_ed.hex_ae.Thm_GlobalTheory_JetPoint_exists_mul_of_approx
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3c.hex_66.Thm_Formalism_L2_Col_map_blockAct
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_dc.hex_40.Thm_GlobalTheory_ExtLatMatrix_extLat_matrix_integral
import Theorems.hex_5f.hex_e4.Thm_GlobalTheory_HAtBasis_mem_HAt_iff
import Theorems.hex_ca.hex_b7.Thm_GlobalTheory_SubstMem_substAdj_sharp_mem
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_subD_sharp_inDeg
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [NumberField K] [Field L] [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.JetPoint
theorem _root_.solution : ClosureIntegral := by
  intro K _ _ w L Γ _ _ v σ hσ ι _ a b hab lam lam' s s' n hw M MW B BW hM hMW κ J hJ F hF
  have hmem : jetMap J n (F : Pol K ι a) ∈ VV K lam' :=
    jetMap_mem hab.le n _ _ (fun ap => GlobalTheory.SubstMem.substAdj_sharp_mem K ι a b hab lam lam' s s' n hw ap _ F.2) J
  rw [GlobalTheory.HAtBasis.mem_HAt_iff K w ι a lam M B hM] at hF
  set Q := subD K ι a b (sharp n (F : Pol K ι a)) with hQ
  set D := ∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ s' τ with hD
  set T := blockAct K (n := b) (fun τ => (BW τ : Matrix (Fin b) (Fin b) K)) with hT
  set d := fun μ => T (monomial (expL μ) (Q.coeff μ)) with hd
  have hH : T (jetMap J n (F : Pol K ι a)) = ∑ μ ∈ Q.support, J (expR μ) • d μ := by
    rw [jetMap_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  have hpt : ∀ ap : ι → Matrix (Fin a) (Fin b) L, admitted v σ M MW ap → ∀ p, ∃ z : L, v z ≤ 1 ∧
      ∑ μ ∈ Q.support, ptTable ap (expR μ) * σ ((d μ).coeff p) = σ D * z := by
    intro ap hap p
    obtain ⟨Z, hZ, hZ'⟩ := point_int v σ hab.le (fun τ => (lam τ).detShift) s' n hw.2.2 B BW ap
      (fun τ => (GlobalTheory.ExtLatMatrix.extLat_matrix_integral K w L Γ v σ hσ).2 a b (M τ) (MW τ) (B τ) (BW τ) (hM τ).2 (hMW τ).2 (ap τ) (hap τ))
      F fun m => (hσ _).mpr (hF m)
    refine ⟨Z.coeff p, hZ p, ?_⟩
    have h1 := congrArg (coeff p) hZ'
    rw [← sum_ptTable, map_sum, coeff_sum, coeff_smul, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, coeff_smul, smul_eq_mul, ← map_monomial, ← map_blockAct, coeff_map]
  have hu : ∀ p, ∃ u : K, w.valuation K u ≤ 1 ∧ (T (jetMap J n (F : Pol K ι a))).coeff p = κ * D * u := by
    intro p
    refine exists_mul_of_approx w v σ hσ _ _ fun ε hε => ?_
    obtain ⟨⟨t, ht⟩, htd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) Q.support
      fun μ => (d μ).coeff p
    have ht0 : algebraMap (𝓞 K) K t ≠ 0 := by simpa using nonZeroDivisors.ne_zero ht
    obtain ⟨k, c, ap, hc, hap, happ⟩ := hJ (ε * algebraMap (𝓞 K) K t) (mul_ne_zero hε ht0)
    choose z hz hz' using fun i => hpt (ap i) (hap i) p
    refine ⟨∑ i, c i * z i, v.map_sum_le fun i _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_one' (hc i) (hz i)
    have h1 : σ ((T (jetMap J n (F : Pol K ι a))).coeff p) - σ (κ * D) * ∑ i, c i * z i =
        ∑ μ ∈ Q.support, (σ (J (expR μ)) - σ κ * ∑ i, c i * ptTable (ap i) (expR μ)) * σ ((d μ).coeff p) := by
      have h2 : σ D * ∑ i, c i * z i =
          ∑ μ ∈ Q.support, (∑ i, c i * ptTable (ap i) (expR μ)) * σ ((d μ).coeff p) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← hz' i, Finset.mul_sum]
        simp only [mul_assoc]
      rw [hH, coeff_sum, map_sum, map_mul, mul_assoc, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [coeff_smul, smul_eq_mul, map_mul]
      ring
    rw [h1]
    refine v.map_sum_le fun μ hμ => ?_
    obtain ⟨y, hy⟩ := htd μ hμ
    have h3 : v (σ (algebraMap (𝓞 K) K t * (d μ).coeff p)) ≤ 1 := by
      rw [hσ, ← Algebra.smul_def]
      exact hy ▸ w.valuation_le_one y
    rw [map_mul]
    refine (mul_le_mul_left (happ _ (GlobalTheory.subD_sharp_inDeg K ι a b hab lam lam' s s' n hw _ F.2 μ hμ)) _).trans ?_
    rw [map_mul, map_mul] at h3
    rw [map_mul, map_mul, mul_assoc]
    exact mul_le_of_le_one_right' h3
  have hfac : detFac s s' B BW = D * ∏ τ, (BW τ : Matrix (Fin b) (Fin b) K).det ^ (lam' τ).detShift := by
    simp only [detFac, hD, detShift_eq hw, Finset.prod_mul_distrib]
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ => zpow_ne_zero _ (B τ).det_ne_zero
  have hW0 : (∏ τ, (BW τ : Matrix (Fin b) (Fin b) K).det ^ (lam' τ).detShift) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun τ _ => zpow_ne_zero _ (BW τ).det_ne_zero
  by_cases hκ : κ = 0
  · refine ⟨0, zero_mem _, Subtype.ext ?_⟩
    have h0 : T (jetMap J n (F : Pol K ι a)) = 0 := by
      ext p
      obtain ⟨u, -, hu'⟩ := hu p
      rw [hu', hκ, zero_mul, zero_mul, coeff_zero]
    have h1 := congrArg (blockAct K (n := b) fun τ => (((BW τ)⁻¹ : GL (Fin b) K) : Matrix (Fin b) (Fin b) K)) h0
    rw [map_zero, hT, ← AlgHom.comp_apply, blockAct_comp] at h1
    simp only [Units.mul_inv, blockAct_one, AlgHom.id_apply] at h1
    rw [smul_zero, coe_jetOp _ _ _ _ _ hmem, h1]
    rfl
  · refine ⟨(κ * detFac s s' B BW)⁻¹ • jetOp lam lam' J n F, ?_, ?_⟩
    · rw [GlobalTheory.HAtBasis.mem_HAt_iff K w ι b lam' MW BW hMW]
      intro p
      obtain ⟨u, hu1, hu'⟩ := hu p
      rw [Submodule.coe_smul, coe_jetOp _ _ _ _ _ hmem, map_smul, coeff_smul, coeff_smul, hu', hfac, smul_eq_mul,
        smul_eq_mul]
      convert hu1 using 2
      field_simp
    · rw [smul_inv_smul₀]
      rw [hfac]
      exact mul_ne_zero hκ (mul_ne_zero hD0 hW0)
end GlobalTheory.JetPoint
