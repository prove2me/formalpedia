-- Prove2me | solution 1 for GlobalTheory.UnrCycExt.exists_unramified_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:26.869737+00:00
-- url     : https://prove2.me/submissions/48926e39-5c1b-472f-a425-d07a12c35671

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicRingEquivAdicCompletionPlaceUnramifiedDegreStatement
import Definitions.hex_20.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootCongrOfDerivUnitStatement
import Definitions.hex_1c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOneStatement
import Definitions.hex_21.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotMemSqOfDerivativeStatement
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMemStatement
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLeStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDiscStatement
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlace
import Theorems.hex_48.hex_10.Thm_GlobalTheory_UnrCycExt_core
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_5d.hex_b2.Thm_GlobalTheory_T_padic_ringEquiv_adicCompletion_place_unramified_degree_one
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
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
import Theorems.hex_86.hex_ea.Thm_ReciprocityTheory_Gal_valuation_eq_one_of_pow_eq_one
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



set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
noncomputable section
open GlobalTheory GlobalTheory.UnrCycExt
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.UnrCycExt
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (g : ℕ)
    [Fact g.Prime] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (n : ℕ) (hn : 0 < n),
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : IsTotallyComplex E') (_ : Algebra E E')
      (_ : Algebra E' Ω) (_ : IsScalarTower E E' Ω) (_ : IsAlgClosure E' Ω) (w' : HeightOneSpectrum (𝓞 E'))
      (_ : IsPlaceOver A w'), ((g : ℕ) : 𝓞 E') ∈ w'.asIdeal ∧ ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2 ∧
      normV w' = g ^ n ∧ (∃ ζ : E', IsPrimitiveRoot ζ (g ^ n - 1)) ∧
      ∀ t ∈ Ine (F := E) A, ∀ e : E', t (algebraMap E' Ω e) = algebraMap E' Ω e := by
  intro E Ω _ _ _ _ _ g _ A w h i hi n hn
  obtain ⟨hg1, hg2, hN⟩ := GlobalTheory.T.padic_ringEquiv_adicCompletion_place_unramified_degree_one E g w i hi
  have hAC : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hgp : g.Prime := Fact.out
  have hgΩ : A.valuation ((g : ℕ) : Ω) < 1 := by
    have := (h ((g : ℕ) : 𝓞 E)).mpr hg1
    simpa using this
  by_cases h4 : 4 ≤ g ^ n
  ·
    have hqΩ : A.valuation ((g ^ n : ℕ) : Ω) < 1 := by
      rw [Nat.cast_pow, Valuation.map_pow]; exact pow_lt_one₀ zero_le hgΩ hn.ne'
    have hN' : A.valuation (((g ^ n - 1 : ℕ)) : Ω) = 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, ← neg_sub, Valuation.map_neg,
        Valuation.map_one_sub_of_lt _ hqΩ]
    haveI : NeZero (((g ^ n - 1 : ℕ)) : Ω) := ⟨by exact_mod_cast (show g ^ n - 1 ≠ 0 by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (g ^ n - 1)
    have hζ1 : A.valuation ζ = 1 := ReciprocityTheory.Gal.valuation_eq_one_of_pow_eq_one A (by omega) hζ.pow_eq_one
    refine GlobalTheory.UnrCycExt.core h hg1 hg2 hN n hn ζ (X ^ (g ^ n - 1) - C 1) (monic_X_pow_sub_C 1 (by omega)) ?_ ?_ ?_
      ζ hζ (IntermediateField.mem_adjoin_simple_self E ζ) (Or.inl (by omega))
    · simp [hζ.pow_eq_one]
    · rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        Valuation.map_mul, Valuation.map_pow, hζ1, one_pow, mul_one]
      have e : algebraMap ℤ Ω (((g ^ n - 1 : ℕ) : ℤ)) = (((g ^ n - 1 : ℕ)) : Ω) := by simp
      rw [e, hN']
      exact lt_irrefl 1
    · have e : ζ ^ (g ^ n) = ζ := by
        rw [show g ^ n = (g ^ n - 1) + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
      rw [e, sub_self, Valuation.map_zero]
      exact zero_lt_one
  · have hn1 : n = 1 := by
      by_contra hne
      have h2 : g ^ 2 ≤ g ^ n := Nat.pow_le_pow_right hgp.pos (by omega)
      have h3 : 4 ≤ g ^ 2 := by nlinarith [hgp.two_le]
      omega
    subst hn1
    have hg3 : g < 4 := by simpa using (show ¬ 4 ≤ g ^ 1 from h4)
    have hg23 : g = 2 ∨ g = 3 := by
      have := hgp.two_le
      omega
    rcases hg23 with rfl | rfl
    ·
      let f : ℤ[X] := X ^ 2 - X + C 2
      have hfm : f.Monic := by
        show (X ^ 2 - X + C 2 : ℤ[X]).Monic
        monicity!
      have hfd : (f.map (algebraMap ℤ Ω)).degree ≠ 0 := by
        rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [hfm.leadingCoeff]; simp)]
        have e : (X ^ 2 - X + C 2 : ℤ[X]).degree = 2 := by compute_degree!
        show (X ^ 2 - X + C 2 : ℤ[X]).degree ≠ 0
        rw [e]; decide
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hfd
      have hαf : aeval α f = 0 := by rw [aeval_def, ← eval_map]; exact hα
      have hα' : α ^ 2 - α + 2 = 0 := by simpa [f, map_ofNat] using hαf
      have h2Ω : A.valuation (2 : Ω) < 1 := by simpa using hgΩ
      refine GlobalTheory.UnrCycExt.core h hg1 hg2 hN 1 hn α f hfm hαf ?_ ?_ 1 (by simpa using IsPrimitiveRoot.one)
        (IntermediateField.one_mem _) (Or.inr ⟨-1, 2, by rw [← hα']; push_cast; ring, by norm_num⟩)
      · have hd : aeval α (derivative f) = -(1 - 2 * α) := by
          simp [f, derivative_X_pow, map_ofNat]
        rw [hd, Valuation.map_neg]
        have hαA : A.valuation α ≤ 1 := (A.valuation_le_one_iff α).mpr
          (ReciprocityTheory.Gal.mem_of_isIntegral_int A ⟨f, hfm, by rw [← aeval_def]; exact hαf⟩)
        have h2α : A.valuation (2 * α) < 1 := by
          rw [Valuation.map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' hαA) h2Ω
        rw [Valuation.map_one_sub_of_lt _ h2α]
        exact lt_irrefl 1
      · have e : α ^ (2 ^ 1) - α = -2 := by linear_combination hα'
        rw [e, Valuation.map_neg]
        exact h2Ω
    ·
      let f : ℤ[X] := X ^ 2 + C 2
      have hfm : f.Monic := by
        show (X ^ 2 + C 2 : ℤ[X]).Monic
        monicity!
      have hfd : (f.map (algebraMap ℤ Ω)).degree ≠ 0 := by
        rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [hfm.leadingCoeff]; simp)]
        have e : (X ^ 2 + C 2 : ℤ[X]).degree = 2 := by compute_degree!
        show (X ^ 2 + C 2 : ℤ[X]).degree ≠ 0
        rw [e]; decide
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hfd
      have hαf : aeval α f = 0 := by rw [aeval_def, ← eval_map]; exact hα
      have hα' : α ^ 2 + 2 = 0 := by simpa [f, map_ofNat] using hαf
      have h3Ω : A.valuation (3 : Ω) < 1 := by simpa using hgΩ
      have h2Ω : A.valuation (2 : Ω) = 1 := by
        rw [show (2 : Ω) = -(1 - 3) by ring, Valuation.map_neg, Valuation.map_one_sub_of_lt _ h3Ω]
      have hαA : A.valuation α ≤ 1 := (A.valuation_le_one_iff α).mpr
        (ReciprocityTheory.Gal.mem_of_isIntegral_int A ⟨f, hfm, by rw [← aeval_def]; exact hαf⟩)
      refine GlobalTheory.UnrCycExt.core h hg1 hg2 hN 1 hn α f hfm hαf ?_ ?_ (-1)
        (by simpa using IsPrimitiveRoot.neg_one 0 (by norm_num))
        (neg_mem (IntermediateField.one_mem _)) (Or.inr ⟨0, 2, by rw [← hα']; push_cast; ring, by norm_num⟩)
      · have hd : aeval α (derivative f) = 2 * α := by
          simp [f, derivative_X_pow, map_ofNat]
        rw [hd]
        intro hlt
        have hsq := pow_lt_one₀ zero_le hlt (two_ne_zero)
        rw [← Valuation.map_pow, show (2 * α) ^ 2 = -(2 * 2 * 2) by linear_combination 4 * hα',
          Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, h2Ω] at hsq
        simp at hsq
      · have e : α ^ (3 ^ 1) - α = -(3 * α) := by linear_combination α * hα'
        rw [e, Valuation.map_neg, Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hαA) h3Ω
end GlobalTheory.UnrCycExt
