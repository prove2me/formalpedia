-- Prove2me | solution 1 for GlobalTheory.CMVal.LatEnt.box_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:28.94038+00:00
-- url     : https://prove2.me/submissions/ab32770a-3f38-4167-9826-cafb416c8de3

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
import Theorems.hex_26.hex_57.Thm_GlobalTheory_CMVal_LatEnt_indicator_box_mul
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_CMVal_LatEnt_one_sub_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_CMVal_LatEnt_out_mk
import Theorems.hex_d9.hex_4b.Thm_GlobalTheory_CMVal_ObjModel_coord_ne
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_38.hex_d1.Thm_GlobalTheory_CMVal_finPart_unifAt
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_62.hex_34.Thm_GlobalTheory_Mem_summable_norm_absNorm_cpow
import Theorems.hex_4a.hex_57.Thm_GlobalTheory_T_exists_uniformiserIdele_multiplicative_on_ideals
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_tsum_ideal_mul_absNorm_cpow_eq_exp_tsum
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}
open Classical
namespace GlobalTheory.CMVal.LatEnt
theorem _root_.solution (hu : IsUnitary χ) (hr : ∀ w, r w ≤ 1) (hχ : ∀ u ∈ congr r, finPart χ u = 1) {s : ℂ} (hs : 1 < s.re) :
    ∃ Z, QSum (congr r) ((box r).indicator (zterm χ s)) Z ∧
      HasProd (fun w => if r w = 1 then (1 - (val χ w : ℂ) * ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ else 1) Z := by
  obtain ⟨t, t1, tmul, tv, tmod, tco, tinj, tsurj⟩ := GlobalTheory.T.exists_uniformiserIdele_multiplicative_on_ideals E
  let C : Ideal (𝓞 E) → Prop := fun I => I ≠ ⊥ ∧ ∀ w, r w ≠ 1 → ¬ w.asIdeal ∣ I
  let X : Ideal (𝓞 E) → ℂ := fun I => if C I then (finPart χ (t I) : ℂ) else 0
  have hX : ∀ I, ‖X I‖ ≤ 1 := fun I => by
    simp only [X]
    split_ifs
    · exact (hu _).le
    · simp
  have hC : ∀ I J, C (I * J) ↔ C I ∧ C J := fun I J => by
    simp only [C, Ne, Ideal.mul_eq_bot, not_or, fun w : HeightOneSpectrum (𝓞 E) => w.prime.dvd_mul (a := I) (b := J)]
    exact ⟨fun h => ⟨⟨h.1.1, fun w hw => (h.2 w hw).1⟩, h.1.2, fun w hw => (h.2 w hw).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun w hw => ⟨h.1.2 w hw, h.2.2 w hw⟩⟩⟩
  have hE := GlobalTheory.tsum_ideal_mul_absNorm_cpow_eq_exp_tsum E X (by simp [X, C])
    (by
      have : C ⊤ := ⟨top_ne_bot, fun w _ h => w.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))⟩
      simp [X, this, t1])
    (fun I J => by
      simp only [X, hC]
      by_cases hI : C I
      · by_cases hJ : C J
        · simp [hI, hJ, tmul I J hI.1 hJ.1]
        · simp [hJ]
      · simp [hI]) hX s hs
  have hS : Summable fun I => X I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) := by
    refine Summable.of_norm_bounded (GlobalTheory.Mem.summable_norm_absNorm_cpow E hs) fun I => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hX I)
  refine ⟨∑' I, X I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s), ?_, ?_⟩
  · have h1 : HasSum ((fun I => X I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) ∘ ((↑) : {I | C I} → _)) _ :=
      (hasSum_subtype_iff_of_support_subset (fun I hI => by
        by_contra h
        exact hI (by simp only [X]; rw [if_neg (show ¬ C I from h), zero_mul]))).2 hS.hasSum
    let f : {I | C I} → (Af E)ˣ ⧸ congr r := fun I => QuotientGroup.mk (t I)
    have hf : Function.Injective f := fun I J h => by
      refine Subtype.ext (tinj _ _ I.2.1 J.2.1 fun w => ?_)
      have h2 := QuotientGroup.eq.1 h
      have e : t J = t I * ((t I)⁻¹ * t J) := by simp
      rw [e]
      show _ = Valued.v ((t I : Af E) w * (((t I)⁻¹ * t J : (Af E)ˣ) : Af E) w)
      rw [map_mul, (h2 w).1, mul_one]
    unfold QSum
    rw [← hf.hasSum_iff]
    · refine h1.congr_fun fun I => ?_
      have hb : t I ∈ box r := fun w => by
        by_cases hw : r w = 1
        · rw [hw]; exact Valuation.map_sub_le _ (tco I I.2.1 w).1 (by simp)
        · rw [(tco I I.2.1 w).2.2 (I.2.2 w hw)]; simp
      show (box r).indicator (zterm χ s) (QuotientGroup.mk (t I) : _ ⧸ congr r).out = X I * _
      rw [out_mk (indicator_box_mul le_rfl hχ s), Set.indicator_of_mem hb, zterm, tmod I I.2.1]
      simp only [X]
      rw [if_pos (show C I from I.2), Complex.ofReal_inv, Complex.ofReal_natCast, Complex.inv_cpow _ _ (by
        rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]
    · intro q hq
      refine Set.indicator_of_notMem (fun hb => hq ?_) _
      have hz : ∀ w, Valued.v ((q.out : Af E) w) ≤ 1 := fun w => by
        have := Valuation.map_add_le Valued.v ((hb w).trans (hr w)) (le_of_eq (map_one _))
        rwa [sub_add_cancel] at this
      obtain ⟨I, hI, hv⟩ := tsurj _ hz
      have hCI : C I := ⟨hI, fun w hw hd => by
        have h3 := Valuation.map_one_add_of_lt Valued.v ((hb w).trans_lt (lt_of_le_of_ne (hr w) hw))
        rw [add_sub_cancel, ← hv] at h3
        exact ((tco I hI w).2.1 hd).ne h3⟩
      refine ⟨⟨I, hCI⟩, ?_⟩
      rw [← q.out_eq]
      refine QuotientGroup.eq.2 fun w => ?_
      have e : (t I : Af E) w * (((t I)⁻¹ * q.out : (Af E)ˣ) : Af E) w = (q.out : Af E) w := by
        show ((t I * ((t I)⁻¹ * q.out) : (Af E)ˣ) : Af E) w = _
        rw [mul_inv_cancel_left]
      have e1 : Valued.v ((((t I)⁻¹ * q.out : (Af E)ˣ) : Af E) w) = 1 := by
        have := congrArg Valued.v e
        rw [map_mul, hv] at this
        exact mul_left_cancel₀ (ObjModel.coord_ne _ w) (this.trans (mul_one _).symm)
      refine ⟨e1, ?_⟩
      by_cases hw : r w = 1
      · rw [hw]; exact Valuation.map_sub_le _ e1.le (by simp)
      · rw [(tco I hI w).2.2 (hCI.2 w hw), one_mul] at e
        exact e ▸ hb w
  · rw [hE]
    have hl : Summable fun P : HeightOneSpectrum (𝓞 E) =>
        -Complex.log (1 - X P.asIdeal * ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-s)) :=
      (Summable.clog_one_sub (hS.comp_injective fun _ _ h => HeightOneSpectrum.ext h)).neg
    refine hl.hasSum.cexp.congr_fun fun w => ?_
    rw [Function.comp_apply, Complex.exp_neg, Complex.exp_log (one_sub_ne_zero (hX _) hs w)]
    by_cases hw : r w = 1
    · have : C w.asIdeal := ⟨w.ne_bot, fun w' hw' h => hw' (by
        rw [HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top (Ideal.le_of_dvd h)).symm, hw])⟩
      simp only [X]
      rw [if_pos hw, if_pos this, tv, finPart_unifAt]
    · simp only [X]
      rw [if_neg hw, if_neg fun h => h.2 w hw dvd_rfl]
      simp
end GlobalTheory.CMVal.LatEnt
