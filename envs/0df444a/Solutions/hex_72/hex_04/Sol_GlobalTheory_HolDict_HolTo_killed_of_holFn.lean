-- Prove2me | solution 1 for GlobalTheory.HolDict.HolTo.killed_of_holFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:51:40.554222+00:00
-- url     : https://prove2.me/submissions/e57a2e90-092b-4fee-a173-3c52b4ffbcb7

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_HolDict_HolTo_isOpen_frDoms
import Theorems.hex_7f.hex_02.Thm_GlobalTheory_HolDict_HolTo_dets_ne
import Theorems.hex_ea.hex_4b.Thm_GlobalTheory_HolDict_HolTo_mul_mem_frDom
import Theorems.hex_65.hex_cd.Thm_GlobalTheory_HolDict_HolTo_derC_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem hasDerivAt_mul_mulSingle_curve_eq_fderiv {P : (ι → Fin n → Fin n → ℂ) → ℂ} (τ : ι) (y : ι → Mt n) (g : ℝ → Mt n)
    (X : Mt n) (g0 : g 0 = 1) (hg : ∀ a b, HasDerivAt (fun t => g t a b) (X a b) 0)
    (hP : DifferentiableAt ℂ P fun σ a b => y σ a b) :
    HasDerivAt (fun t : ℝ => P fun σ a b => (y σ * (Pi.mulSingle τ (g t) : ι → Mt n) σ) a b)
      (fderiv ℂ P (fun σ a b => y σ a b) (fun σ a b => (y σ * (Pi.single τ X : ι → Mt n) σ) a b)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => fun σ a b => (y σ * (Pi.mulSingle τ (g t) : ι → Mt n) σ) a b)
      (fun σ a b => (y σ * (Pi.single τ X : ι → Mt n) σ) a b) 0 := by
    rw [hasDerivAt_pi]; intro σ
    rw [hasDerivAt_pi]; intro a
    rw [hasDerivAt_pi]; intro b
    by_cases hσ : σ = τ
    · subst hσ
      simp only [Pi.mulSingle_eq_same, Pi.single_eq_same, Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun c _ => (hg c b).const_mul _
    · simp only [Pi.mulSingle_eq_of_ne hσ, Pi.single_eq_of_ne hσ, Matrix.mul_one, Matrix.mul_zero,
        Matrix.zero_apply]
      exact hasDerivAt_const _ _
  have h0 : (fun σ a b => y σ a b) = (fun t : ℝ => fun σ a b => (y σ * (Pi.mulSingle τ (g t) : ι → Mt n) σ) a b) 0 := by
    funext σ a b
    simp [g0]
  exact (hP.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hc h0
end GlobalTheory.HolDict.HolTo
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HolDict.HolTo
theorem _root_.solution {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
    (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) {f : (ι → Mt n) → ℂ} (hf : HolFn Hm q x₀ w f) : KilledFn Hm x₀ w f := by
  obtain ⟨P, ⟨hPd, hPw⟩, hfP⟩ := hf
  intro τ a c hac u hu
  obtain ⟨_, hx⟩ := dets_ne (h τ)
  have hxu : IsUnit (x₀ τ).det := isUnit_iff_ne_zero.mpr hx
  rw [derC_eq h hPd hfP τ _ hu, hfP u hu]
  set E : Mt n := Matrix.single a c 1 with hE
  have hy : (fun σ a b => (u σ * x₀ σ : Mt n) a b) ∈ frDoms Hm q := fun σ => mul_mem_frDom (h σ) (hu σ)
  have hPd' : DifferentiableAt ℂ P (fun σ a b => (u σ * x₀ σ : Mt n) a b) :=
    hPd.differentiableAt ((isOpen_frDoms Hm q).mem_nhds hy)
  have hg : ∀ a' b', HasDerivAt (fun t : ℝ => ((1 : Mt n) + (t : ℂ) • E) a' b') (E a' b') 0 := by
    intro a' b'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (E a' b')).const_add _).congr_deriv (by simp)
  have hd := hasDerivAt_mul_mulSingle_curve_eq_fderiv (P := P) τ (fun σ => u σ * x₀ σ) (fun t : ℝ => (1 : Mt n) + (t : ℂ) • E) E
    (by simp) hg hPd'
  have htang : tang τ u x₀ (x₀ τ * E * (x₀ τ)⁻¹) =
      fun σ a b => ((u σ * x₀ σ) * (Pi.single τ E : ι → Mt n) σ) a b := by
    funext σ
    show (u σ * (Pi.single τ (x₀ τ * E * (x₀ τ)⁻¹) : ι → Mt n) σ * x₀ σ : Mt n) =
      (u σ * x₀ σ) * (Pi.single τ E : ι → Mt n) σ
    by_cases hσ : σ = τ
    · subst hσ
      rw [Pi.single_eq_same, Pi.single_eq_same]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ hxu, Matrix.mul_one]
    · rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
  have upT : ∀ t : ℝ, ((1 : Mt n) + (t : ℂ) • E).det ≠ 0 →
      ∀ σ, UpT ((Pi.mulSingle τ ((1 : Mt n) + (t : ℂ) • E) : ι → Mt n) σ) := by
    intro t ht σ
    by_cases hσ : σ = τ
    · subst hσ
      rw [Pi.mulSingle_eq_same]
      refine ⟨ht, fun a' c' hca => ?_⟩
      have hne : a' ≠ c' := ne_of_gt hca
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, hE, Matrix.single_apply,
        zero_add, smul_eq_mul]
      split_ifs with hh
      · obtain ⟨rfl, rfl⟩ := hh
        exact absurd hac (not_le.mpr hca)
      · simp
    · rw [Pi.mulSingle_eq_of_ne hσ]
      exact ⟨by simp, fun a' c' hca => Matrix.one_apply_ne (ne_of_gt hca)⟩
  have hw : ∀ t : ℝ, ((1 : Mt n) + (t : ℂ) • E).det ≠ 0 →
      P (fun σ a b => ((u σ * x₀ σ) * (Pi.mulSingle τ ((1 : Mt n) + (t : ℂ) • E) : ι → Mt n) σ) a b) =
      (∏ σ, ∏ a', ((Pi.mulSingle τ ((1 : Mt n) + (t : ℂ) • E) : ι → Mt n) σ a' a') ^ w σ a') *
        P (fun σ a b => (u σ * x₀ σ : Mt n) a b) :=
    fun t ht => hPw _ hy _ (upT t ht)
  have hprod : ∀ t : ℝ,
      (∏ σ, ∏ a', ((Pi.mulSingle τ ((1 : Mt n) + (t : ℂ) • E) : ι → Mt n) σ a' a') ^ w σ a') =
      if a = c then (1 + (t : ℂ)) ^ w τ a else 1 := by
    intro t
    rw [Finset.prod_eq_single τ (fun σ _ hσ => by simp [Pi.mulSingle_eq_of_ne hσ]) (by simp),
      Pi.mulSingle_eq_same]
    split_ifs with hh
    · subst hh
      rw [Finset.prod_eq_single a (fun a' _ ha' => by
        simp [hE, Matrix.single_apply, Ne.symm ha']) (by simp)]
      simp [hE, Matrix.single_apply]
    · refine Finset.prod_eq_one fun a' _ => ?_
      have hn : ¬ (a = a' ∧ c = a') := fun hh2 => hh (hh2.1.trans hh2.2.symm)
      simp [hE, Matrix.single_apply, hn]
  have hcont : Continuous fun t : ℝ => ((1 : Mt n) + (t : ℂ) • E).det :=
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).matrix_det
  have hev : ∀ᶠ t : ℝ in nhds (0 : ℝ), ((1 : Mt n) + (t : ℂ) • E).det ≠ 0 :=
    hcont.continuousAt.eventually_ne (by simp)
  have hR : HasDerivAt (fun t : ℝ => (if a = c then (1 + (t : ℂ)) ^ w τ a else 1) *
      P (fun σ a b => (u σ * x₀ σ : Mt n) a b))
      ((if a = c then (w τ a : ℂ) else 0) * P (fun σ a b => (u σ * x₀ σ : Mt n) a b)) 0 := by
    apply HasDerivAt.mul_const
    split_ifs with hh
    · have h0 := (hasDerivAt_zpow (w τ a) (1 + 0 : ℂ) (Or.inl (by norm_num))).comp (0 : ℂ)
        ((hasDerivAt_id' (0 : ℂ)).const_add 1)
      have h1 : HasDerivAt (fun s : ℂ => (1 + s) ^ w τ a) (w τ a : ℂ) ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        convert h0 using 1
        all_goals first | rfl | simp [Function.comp_def]
      exact h1.comp_ofReal
    · exact hasDerivAt_const _ _
  have hL : HasDerivAt (fun t : ℝ => P (fun σ a b => ((u σ * x₀ σ) *
      (Pi.mulSingle τ ((1 : Mt n) + (t : ℂ) • E) : ι → Mt n) σ) a b))
      ((if a = c then (w τ a : ℂ) else 0) * P (fun σ a b => (u σ * x₀ σ : Mt n) a b)) 0 :=
    hR.congr_of_eventuallyEq (hev.mono fun t ht => by beta_reduce; rw [hw t ht, hprod t])
  rw [htang]
  have hU := hd.unique hL
  rw [hU]
  split_ifs <;> simp
end GlobalTheory.HolDict.HolTo
