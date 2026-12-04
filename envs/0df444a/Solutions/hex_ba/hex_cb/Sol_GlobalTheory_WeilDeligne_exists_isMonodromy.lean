-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.exists_isMonodromy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:52:46.101236+00:00
-- url     : https://prove2.me/submissions/4fc0120c-a1e2-4457-b45b-f51d348fdf0b

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_exp_eq
import Theorems.hex_c5.hex_8a.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_pow_unipotent
import Theorems.hex_9f.hex_72.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_open_normal
import Theorems.hex_7a.hex_c3.Thm_GlobalTheory_WeilDeligne_MonodromyThm_near_mem_nhds
import Theorems.hex_47.hex_67.Thm_GlobalTheory_WeilDeligne_MonodromyThm_eq_one_of_ker
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_WeilDeligne_compactSpace_Ine
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_bf.hex_dd.Thm_GlobalTheory_WeilDeligne_exp_add_smul
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t)
    (hr : Continuous fun g => (r g : Matrix n n (Qbar l))) : ∃ N, IsMonodromy t r N := by
  have := compactSpace_Ine (E := E) A
  obtain ⟨U, hn, hU, hsub⟩ := exists_open_normal (near_mem_nhds hr one_pos)
  set U' := U.subgroupOf (Ine (F := E) A)
  have hU' : IsOpen (U' : Set (Ine (F := E) A)) := hU.preimage continuous_subtype_val
  have inj : ∀ σ τ : Ine (F := E) A, tval t σ = tval t τ → t σ = t τ := fun σ τ e =>
    Multiplicative.toAdd.injective (Subtype.ext ((algebraMap ℚ_[l] (Qbar l)).injective e))
  have key : ∀ σ ∈ U', ∀ τ ∈ U', t σ = t τ → r σ = r τ := fun σ hσ τ hτ e => by
    have := eq_one_of_ker h hl ht hr (σ := σ⁻¹ * τ) (by simp [e])
      (hsub (show σ⁻¹ * τ ∈ U' from mul_mem (inv_mem hσ) hτ))
    rwa [Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv, inv_mul_eq_one] at this
  obtain ⟨σ₁, h1, h1'⟩ := ht.exists_tval_ne_zero hU'
  have h2 := key (ineConj (frob h) σ₁) (hn.conj_mem _ h1 _) (σ₁ ^ normV w) (pow_mem h1 _)
    (inj _ _ (by rw [ht.tval_ineConj hl, deg_frob, zpow_one, tval_pow]))
  obtain ⟨d, hd, hnil⟩ := exists_pow_unipotent (P := r (frob h)) (M := r σ₁) (one_lt_normV w)
    (by rw [← map_pow, ← Subgroup.coe_pow, ← h2, ← map_inv, ← map_mul, ← map_mul]; rfl)
  obtain ⟨Y, hY, eY⟩ := exists_exp_eq hnil
  set σ₀ := σ₁ ^ d with hσ₀
  have h0 : σ₀ ∈ U' := pow_mem h1 _
  have h0' : tval t σ₀ ≠ 0 := by
    rw [hσ₀, tval_pow]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') h1'
  set N := (tval t σ₀)⁻¹ • Y with hN
  have hNn : IsNilpotent N := hY.smul _
  have e0 : (r σ₀ : Matrix n n (Qbar l)) = exp (tval t σ₀ • N) := by
    rw [hN, smul_inv_smul₀ h0', eY, hσ₀, Subgroup.coe_pow, map_pow]
  have ct : Continuous fun σ => (t σ).toAdd := continuous_toAdd.comp ht.1
  have ce : Continuous fun σ => exp (tval t σ • N) := by
    obtain ⟨k, hk⟩ := hNn
    have c1 : Continuous (tval t) :=
      (continuous_algebraMap _ _).comp (continuous_subtype_val.comp ct)
    have : ∀ σ, exp (tval t σ • N) =
        ∑ i ∈ Finset.range k, tval t σ ^ i • (((i.factorial : ℚ)⁻¹) • N ^ i) := fun σ => by
      rw [exp_eq_sum (k := k) (by rw [_root_.smul_pow, hk, smul_zero])]
      exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_pow, smul_comm]
    simp only [this]
    fun_prop
  let S : Set (Ine (F := E) A) :=
    (U' : Set _) ∩ {σ | (r σ : Matrix n n (Qbar l)) = exp (tval t σ • N)}
  have hS : IsClosed ((fun σ => (t σ).toAdd) '' S) :=
    (((U'.isClosed_of_isOpen hU').inter
      (isClosed_eq (hr.comp continuous_subtype_val) ce)).isCompact.image ct).isClosed
  have hk : ∀ k : ℕ, σ₀ ^ k ∈ S := fun k => ⟨pow_mem h0 k, by
    show _ = _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [_root_.pow_succ, tval_mul, exp_add_smul hNn, ← ih, ← e0, Subgroup.coe_mul, map_mul,
        Units.val_mul]⟩
  have hall : ∀ c : ℤ_[l], c * (t σ₀).toAdd ∈ (fun σ => (t σ).toAdd) '' S := fun c =>
    PadicInt.denseRange_natCast.induction_on c (hS.preimage (continuous_mul_const _))
      fun k => ⟨_, hk k, by simp⟩
  have h3 : (t σ₀).toAdd ≠ 0 := fun e => h0' (by simp [tval, e])
  refine ⟨N, .of_nhds hNn ?_⟩
  filter_upwards [hU'.mem_nhds U'.one_mem, (isOpen_lt ct.norm continuous_const).mem_nhds
    (show ‖(t 1).toAdd‖ < ‖(t σ₀).toAdd‖ by simpa using h3)] with σ hσ hlt
  obtain ⟨c, hc⟩ : (t σ₀).toAdd ∣ (t σ).toAdd := by
    rcases ValuationRing.dvd_total (t σ₀).toAdd (t σ).toAdd with H | ⟨c, hc⟩
    · exact H
    · rw [hc, norm_mul] at hlt
      exact absurd (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)) hlt.not_ge
  obtain ⟨τ, hτ, e⟩ := hall c
  have e' : t τ = t σ := Multiplicative.toAdd.injective (e.trans (by rw [hc, mul_comm]))
  rw [key σ hσ τ hτ.1 e'.symm, hτ.2, tval, tval, e']
end GlobalTheory.WeilDeligne
