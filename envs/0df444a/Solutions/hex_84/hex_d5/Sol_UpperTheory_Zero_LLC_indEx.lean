-- Prove2me | solution 1 for UpperTheory.Zero.LLC.indEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:04:47.14065+00:00
-- url     : https://prove2.me/submissions/9ce9318f-b02e-4c4a-af1f-fafdbe421d1c

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_8e.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_IsSemisimpleInducedParam
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_26.hex_69.Thm_GlobalTheory_GLp_ParInd_InQ_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_WeilDeligne_charpoly_diagEnd
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_WeilDeligne_compactSpace_Ine
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_WeilDeligne_exists_eq_zpow_mul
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace UpperTheory.Zero.LLC.InducedExistence
private theorem perEquiv_symm {n : ℕ} {hn : 0 < n} {b : ℂ} {hb : b ≠ 0} (g : Fin n → ℂ) (i : Fin n) :
    ((perEquiv n hn hb).symm g).1 (i : ℕ) = g i := perExt_coe hn b g i
private theorem isSemisimple_of_pow_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) {N : ℕ}
    (hN : N ≠ 0) {s : ℂ} (hs : s ≠ 0) (h : T ^ N = s • 1) : T.IsSemisimple := by
  have hsep : (X ^ N - C s : ℂ[X]).Separable := separable_X_pow_sub_C s (by exact_mod_cast hN) hs
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  simp [h, Algebra.algebraMap_eq_smul_one]
private theorem single_mem {ι G : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → G → ℂ)
    (hχ : ∀ i i', i ≠ i' → ∃ g, χ i g ≠ χ i' g) (U : Submodule ℂ (ι → ℂ))
    (hU : ∀ g, ∀ u ∈ U, (fun i => χ i g * u i) ∈ U) (i : ι) :
    ∀ (s : ℕ) (u : ι → ℂ), u ∈ U → u i ≠ 0 → (Finset.univ.filter fun k => u k ≠ 0).card = s →
      Pi.single i 1 ∈ U := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro u hu hi hs
    by_cases hex : ∃ i', i' ≠ i ∧ u i' ≠ 0
    · obtain ⟨i', hne, hi'⟩ := hex
      obtain ⟨g, hg⟩ := hχ i i' hne.symm
      let u' : ι → ℂ := (fun k => χ k g * u k) - χ i' g • u
      have hu' : u' ∈ U := U.sub_mem (hU g u hu) (U.smul_mem _ hu)
      have h1 : u' i ≠ 0 := by
        have : u' i = (χ i g - χ i' g) * u i := by simp [u']; ring
        rw [this]
        exact mul_ne_zero (sub_ne_zero.2 hg) hi
      have h2 : u' i' = 0 := by simp [u']
      have hlt : (Finset.univ.filter fun k => u' k ≠ 0).card < s := by
        rw [← hs]
        refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          intro h0
          exact hk (by simp [u', h0])
        · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i', hi'⟩)
          exact (Finset.mem_filter.1 this).2 h2
      exact ih _ hlt u' hu' h1 rfl
    · have h4 : (u i)⁻¹ • u = Pi.single i 1 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · have : u k = 0 := by
            by_contra h0
            exact hex ⟨k, hk, h0⟩
          simp [hk, this]
      exact h4 ▸ U.smul_mem _ hu
private theorem det_shift {n : ℕ} (hn : 0 < n) {b : ℂ} (hb : b ≠ 0) (S : Module.End ℂ (per n b))
    (hS : ∀ f j, (S f).1 j = f.1 (j + 1)) : LinearMap.det S = (-1) ^ (n - 1) * b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e := perEquiv (m + 1) hn hb
  let wt : Fin (m + 1) → ℂ := fun k => if k = 0 then b else 1
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (Matrix.diagonal wt).submatrix (finRotate (m + 1)) id
  have hM : e.conj S = Matrix.toLin' M := by
    refine LinearMap.ext fun g => funext fun i => ?_
    have h1 : (e.conj S) g i = (e.symm g).1 ((i : ℕ) + 1) := by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      show (S (e.symm g)).1 ((i : ℕ) : ℤ) = _
      rw [hS]
    have h2 : (Matrix.toLin' M) g i = wt (finRotate (m + 1) i) * g (finRotate (m + 1) i) := by
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.diagonal_apply]
    rw [h1, h2]
    by_cases hi : (i : ℕ) = m
    · have hl : i = Fin.last m := Fin.ext hi
      have h3 := (e.symm g).2 0
      have h4 : (e.symm g).1 0 = g 0 := by
        simpa using perEquiv_symm (hn := hn) (hb := hb) g 0
      rw [hl, finRotate_last]
      simp only [wt, if_true]
      rw [← h4, ← h3]
      congr 1
      simp
    · have hlt : (i : ℕ) < m := by omega
      have h5 : finRotate (m + 1) i = ⟨(i : ℕ) + 1, by omega⟩ := finRotate_of_lt hlt
      have h6 : ((i : ℕ) : ℤ) + 1 = (((⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ) := by simp
      have h7 : wt ⟨(i : ℕ) + 1, by omega⟩ = 1 := if_neg fun h0 => by
        have := congrArg Fin.val h0
        simp at this
      rw [h5, h6, perEquiv_symm, h7, one_mul]
  have hdet : LinearMap.det S = LinearMap.det (e.conj S) := (LinearMap.det_conj S e).symm
  rw [hdet, hM, LinearMap.det_toLin', Matrix.det_permute, Matrix.det_diagonal, sign_finRotate]
  simp [wt, Finset.prod_ite_eq']
section Weil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
private theorem continuous_cj (φ : Weil h) (m : ℤ) : Continuous (cj φ m) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun t : Ine (F := E) A => ((φ ^ m : Weil h) : G E Ω) * (t : G E Ω) * (((φ ^ m : Weil h) : G E Ω))⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const
private theorem tau_ineIncl {φ : Weil h} (hφ : deg φ = 1) (t : Ine (F := E) A) : tau hφ (ineIncl h t) = t :=
  Subtype.ext (by simp [tau])
section Rho
variable {φ : Weil h} (hφ : deg φ = 1) {η : ℤ → (Ine (F := E) A →* ℂˣ)} {n : ℕ} {b : ℂ}
  (h1 : ∀ (j : ℤ) (t t' : Ine (F := E) A), ineIncl h t' = φ * ineIncl h t * φ⁻¹ → η j t' = η (j + 1) t)
  (h2 : ∀ j j' : ℤ, η j = η j' ↔ (n : ℤ) ∣ j - j')
private theorem rho_ine (t : Ine (F := E) A) (f : per n b) (j : ℤ) :
    (rho0 hφ b h1 h2 (ineIncl h t) f).1 j = ((η j t : ℂˣ) : ℂ) * f.1 j := by
  show ((η (j + deg (ineIncl h t)) (tau hφ (ineIncl h t)) : ℂˣ) : ℂ) * f.1 (j + deg (ineIncl h t)) = _
  rw [tau_ineIncl, deg_ineIncl, add_zero]
private theorem rho_zpow (m : ℤ) (f : per n b) (j : ℤ) :
    (rho0 hφ b h1 h2 (φ ^ m) f).1 j = f.1 (j + m) := by
  show ((η (j + deg (φ ^ m)) (tau hφ (φ ^ m)) : ℂˣ) : ℂ) * f.1 (j + deg (φ ^ m)) = _
  have : deg (φ ^ m) = m := by simp [hφ]
  rw [tau_zpow, this]
  simp
include h1 h2 in
private theorem isSmooth_inducedParam (hn : 0 < n) (h0 : IsOpen ((η 0).ker : Set (Ine (F := E) A))) :
    IsSmooth (rho0 hφ b h1 h2) := by
  have hk : ∀ j : ℤ, IsOpen {t : Ine (F := E) A | η j t = 1} := fun j => by
    have : {t : Ine (F := E) A | η j t = 1} = cj φ j ⁻¹' ((η 0).ker : Set (Ine (F := E) A)) := by
      ext t
      have e1 := eta_cj h1 j 0 t
      rw [zero_add] at e1
      simp [e1, MonoidHom.mem_ker]
    rw [this]
    exact h0.preimage (continuous_cj φ j)
  refine IsSmooth.of_open (U := ⋂ i : Fin n, {t : Ine (F := E) A | η ((i : ℕ) : ℤ) t = 1})
    (isOpen_iInter_of_finite fun i => hk _) (by simp) fun t ht => ?_
  refine LinearMap.ext fun f => Subtype.ext (funext fun j => ?_)
  rw [rho_ine]
  have hn' : (n : ℤ) ≠ 0 := by omega
  have e0 : 0 ≤ j % n := Int.emod_nonneg _ hn'
  have e1 : j % n < n := Int.emod_lt_of_pos _ (by omega)
  have e2 : (((j % n).toNat : ℕ) : ℤ) = j % n := Int.toNat_of_nonneg e0
  let i : Fin n := ⟨(j % n).toNat, by omega⟩
  have e3 : η j = η (((i : ℕ)) : ℤ) := (h2 _ _).2 (by
    show (n : ℤ) ∣ j - (((j % n).toNat : ℕ) : ℤ)
    rw [e2]
    exact Int.dvd_self_sub_emod)
  have e4 : η (((i : ℕ)) : ℤ) t = 1 := Set.mem_iInter.1 ht i
  rw [e3, e4]
  simp
include h1 h2 in
private theorem isSemisimple_inducedParam (hn : 0 < n) (hb : b ≠ 0) (hs : IsSmooth (rho0 hφ b h1 h2)) (σ : Weil h) :
    Module.End.IsSemisimple (rho0 hφ b h1 h2 σ) := by
  have := compactSpace_Ine (E := E) A
  obtain ⟨τ, hτ⟩ := exists_eq_zpow_mul hφ (σ ^ n)
  have hfin : Finite (Ine (F := E) A ⧸ ((rho0 hφ b h1 h2).comp (ineIncl h)).ker) :=
    Subgroup.quotient_finite_of_isOpen _ hs
  obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := ((rho0 hφ b h1 h2).comp (ineIncl h)).ker) Subgroup.index_ne_zero_of_finite τ
  have e1 : rho0 hφ b h1 h2 (φ ^ deg (σ ^ n)) = (b ^ deg σ) • 1 :=
    LinearMap.ext fun f => Subtype.ext (funext fun j => by
      rw [rho_zpow, deg_pow, mul_comm]
      simpa using per_add_mul hb f.2 (deg σ) j)
  have e2 : rho0 hφ b h1 h2 (ineIncl h τ) ^ m = 1 := by
    rw [← map_pow, ← map_pow]
    exact hm
  have e3 : rho0 hφ b h1 h2 σ ^ (n * m) = ((b ^ deg σ) ^ m) • 1 := by
    rw [pow_mul, ← map_pow, hτ, map_mul, e1, smul_mul_assoc, one_mul, _root_.smul_pow, e2]
  exact isSemisimple_of_pow_eq _ (by positivity) (pow_ne_zero _ (zpow_ne_zero _ hb)) e3
end Rho
end Weil
end UpperTheory.Zero.LLC.InducedExistence
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory.Zero.LLC.InducedExistence
namespace UpperTheory.Zero.LLC
theorem _root_.solution :
    UpperTheory.Zero.LLC.IndEx := by
  intro E Ω _ _ _ _ _ A w h φ hφ n hn η h0 h1 h2 c hc
  classical
  have hb : ((-1 : ℂ) ^ (n - 1) * c) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  obtain ⟨b, hbdef⟩ : ∃ b, b = (-1 : ℂ) ^ (n - 1) * c := ⟨_, rfl⟩
  rw [← hbdef] at hb
  let e := perEquiv n hn hb
  haveI : FiniteDimensional ℂ (per n b) := Module.Finite.equiv e.symm
  have hsm := isSmooth_inducedParam (b := b) hφ h1 h2 hn h0
  let a0 : WDRep h (per n b) :=
    { ρ := rho0 hφ b h1 h2
      N := 0
      smooth := hsm
      semisimple := isSemisimple_inducedParam hφ h1 h2 hn hb hsm
      nilpotent := IsNilpotent.zero
      comm := fun σ => by simp }
  let a := a0.transport e
  have hV : WD.mk a = WD.mk a0 := (WD.sound (a0.iso_transport e)).symm
  have hρ : ∀ σ g, a.ρ σ g = e (a0.ρ σ (e.symm g)) := fun σ g => rfl
  have hact : ∀ (t : Ine (F := E) A) (g : Fin n → ℂ) (i : Fin n),
      a.ρ (ineIncl h t) g i = ((η ((i : ℕ) : ℤ) t : ℂˣ) : ℂ) * g i := fun t g i => by
    rw [hρ]
    show (rho0 hφ b h1 h2 (ineIncl h t) (e.symm g)).1 ((i : ℕ) : ℤ) = _
    rw [rho_ine, perEquiv_symm]
  have hsh : ∀ (m : ℤ) (g : Fin n → ℂ) (i : Fin n),
      a.ρ (φ ^ m) g i = (e.symm g).1 (((i : ℕ) : ℤ) + m) := fun m g i => by
    rw [hρ]
    show (rho0 hφ b h1 h2 (φ ^ m) (e.symm g)).1 ((i : ℕ) : ℤ) = _
    rw [rho_zpow]
  refine ⟨WD.mk a, ⟨n, a, rfl, ?_⟩, by simp, ?_, fun t => ?_, fun hw => ⟨n, a, rfl, fun σ hσ => ?_⟩⟩
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Subrepresentation a.ρ) := ⟨⊥, ⊤, fun h' => by
      have := congrArg Subrepresentation.toSubmodule h'
      exact bot_ne_top (α := Submodule ℂ (Fin n → ℂ)) this⟩
    refine ⟨fun U => ?_⟩
    by_cases hU : U.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
    · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 hu0
      let χ : Fin n → Ine (F := E) A → ℂ := fun i t => ((η ((i : ℕ) : ℤ) t : ℂˣ) : ℂ)
      have hχ : ∀ i i', i ≠ i' → ∃ t, χ i t ≠ χ i' t := fun i i' hne => by
        by_contra hall
        push_neg at hall
        have e1 : η ((i : ℕ) : ℤ) = η ((i' : ℕ) : ℤ) := MonoidHom.ext fun t => Units.ext (hall t)
        have e2 := (h2 _ _).1 e1
        have e3 := Int.eq_zero_of_abs_lt_dvd e2 (abs_lt.2 ⟨by omega, by omega⟩)
        exact hne (Fin.ext (by omega))
      have hst : ∀ t, ∀ u ∈ U.toSubmodule, (fun i => χ i t * u i) ∈ U.toSubmodule := fun t u hu => by
        have e1 := U.apply_mem_toSubmodule (ineIncl h t) hu
        have e2 : a.ρ (ineIncl h t) u = fun i => χ i t * u i := funext fun i => hact t u i
        rwa [e2] at e1
      have hk : ∀ k : Fin n, (Pi.single k 1 : Fin n → ℂ) ∈ U.toSubmodule := fun k => by
        have hv := U.apply_mem_toSubmodule (φ ^ (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ))) hu
        refine single_mem χ hχ U.toSubmodule hst k _ _ hv ?_ rfl
        rw [hsh, add_sub_cancel, perEquiv_symm]
        exact hi
      refine eq_top_iff.2 fun g _ => ?_
      have e1 : g = ∑ k, g k • (Pi.single k 1 : Fin n → ℂ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e1]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hk k)
  · have hS : ∀ (f : per n b) (j : ℤ), (a0.ρ φ f).1 j = f.1 (j + 1) := fun f j => by
      have := rho_zpow hφ h1 h2 1 f j
      rwa [zpow_one] at this
    rw [hV, WD.eig_mk, ← Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
      det_shift hn hb _ hS, hbdef, ← mul_assoc, ← mul_pow]
    simp
  · have e1 : e.conj (a0.ρ (ineIncl h t)) = diagEnd fun i : Fin n => ((η ((i : ℕ) : ℤ) t : ℂˣ) : ℂ) :=
      LinearMap.ext fun g => funext fun i => hact t g i
    rw [WD.inePol_of_mem_Ine _ t.2, hV, WD.charPol_mk]
    show (a0.ρ (ineIncl h t)).charpoly = _
    rw [← e.charpoly_conj, e1, charpoly_diagEnd]
    exact Fin.prod_univ_eq_prod_range (fun k : ℕ => X - C ((η (k : ℤ) t : ℂˣ) : ℂ)) n
  · let t : Ine (F := E) A := ⟨σ, hσ.1⟩
    have e0 : σ = ineIncl h t := Subtype.ext rfl
    have e1 : a0.ρ σ = 1 := by
      rw [e0]
      refine LinearMap.ext fun f => Subtype.ext (funext fun j => ?_)
      show (rho0 hφ b h1 h2 (ineIncl h t) f).1 j = f.1 j
      rw [rho_ine, hw j t hσ]
      simp
    exact (a0.iso_transport e).ρ_eq_one e1
end UpperTheory.Zero.LLC
