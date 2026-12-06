-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.value_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:43.548593+00:00
-- url     : https://prove2.me/submissions/2116448d-b38d-4398-a4eb-8d8963ae5e79

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_08.hex_56.Thm_GlobalTheory_NormOneUnit_evP_toRInt
import Theorems.hex_87.hex_ef.Thm_GlobalTheory_NormOneUnit_valued_lt_of_mem
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_a1.hex_71.Thm_GlobalTheory_HeckeProduct_localIdele_snd_ne
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_HeckeProduct_localIdele_snd_self
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a0.hex_ad.Thm_GlobalTheory_Mem_Chr_Model_localIdele_snd_ne
import Theorems.hex_74.hex_52.Thm_GlobalTheory_Mem_Chr_Model_localIdele_snd_self
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_7b.hex_ae.Thm_GlobalTheory_Mem_ReadEx_le_exp_neg_one
import Theorems.hex_d7.hex_8e.Thm_GlobalTheory_Mem_ReadEx_map_toIdl_eq_one
import Theorems.hex_25.hex_4a.Thm_GlobalTheory_Mem_ReadEx_toIdl_snd
import Theorems.hex_13.hex_4c.Thm_Neutral_B1_localIdele_snd_self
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
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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


section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Local
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
end Local
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem valued_eq_one_of_valued_sub_lt_one_of_eq_one {Q : HeightOneSpectrum (𝓞 E)} {a c : Q.adicCompletion E}
    (hc : Valued.v c = 1) (h : Valued.v (a - c) < 1) : Valued.v a = 1 := by
  have e : a = (a - c) + c := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact h), hc]
private theorem afIso_units_inv_mul_self_eq_one (z : (AfE F E)ˣ) (Q : HeightOneSpectrum (𝓞 E)) :
    afIso F E ((z⁻¹ : (AfE F E)ˣ) : AfE F E) Q * afIso F E (z : AfE F E) Q = 1 := by
  have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (Units.inv_mul z))
  simp only [map_mul, map_one] at e
  exact e
private theorem mem_intU_of_forall_valued_afIso_eq_one {z : (AfE F E)ˣ}
    (hz : ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v (afIso F E (z : AfE F E) Q) = 1) : z ∈ intU F E := by
  rw [intU, Submonoid.mem_units_iff]
  refine ⟨(mem_rInt_iff F E _).mpr fun Q => (hz Q).le, (mem_rInt_iff F E _).mpr fun Q => ?_⟩
  have e := congrArg Valued.v (afIso_units_inv_mul_self_eq_one z Q)
  rw [map_mul, hz Q, mul_one, map_one] at e
  exact e.le
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
end Res
section Main
variable {X : Fields} {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Main
end GlobalTheory.NormOneUnit
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) {P : HeightOneSpectrum (𝓞 E)} {u : (AfE F E)ˣ} {y : RInt F E}
    (hy : (y : AfE F E) = u) {b : 𝓞 E} (hb : b ∉ P.asIdeal) {x : Eˣ} (hx : (x : E) = b)
    (h1 : y - toRInt F E b ∈ P.asIdeal.map (toRInt F E))
    (h2 : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → y - 1 ∈ Q.asIdeal.map (toRInt F E)) :
    u ∈ intU F E ∧ σ ((μ u : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by

  have hb1 : Valued.v (algebraMap E (P.adicCompletion E) (b : E)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact val_eq_one hb
  have hP : Valued.v (evP F P (u : AfE F E) - algebraMap E (P.adicCompletion E) (b : E)) < 1 := by
    have := valued_lt_of_mem h1
    rwa [AddSubgroupClass.coe_sub, map_sub, evP_toRInt, hy] at this
  have hQ : ∀ Q, Q ≠ P → Valued.v (evP F Q (u : AfE F E) - 1) < 1 := by
    intro Q hQ
    have := valued_lt_of_mem (h2 Q hQ)
    rwa [AddSubgroupClass.coe_sub, OneMemClass.coe_one, map_sub, map_one, hy] at this
  have hu : ∀ Q, Valued.v (afIso F E (u : AfE F E) Q) = 1 := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      exact valued_eq_one_of_valued_sub_lt_one_of_eq_one hb1 hP
    · exact valued_eq_one_of_valued_sub_lt_one_of_eq_one (map_one _) (hQ Q hQP)
  have huI : u ∈ intU F E := mem_intU_of_forall_valued_afIso_eq_one hu
  refine ⟨huI, ?_⟩

  set a := Neutral.B1.localIdele E P (atFin P x) with ha
  set w : (AfE F E)ˣ := finAf F E a with hw
  have hwP : afIso F E (w : AfE F E) P = algebraMap E (P.adicCompletion E) (b : E) := by
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_self, ← hx]
    rfl
  have hwQ : ∀ Q, Q ≠ P → afIso F E (w : AfE F E) Q = 1 := by
    intro Q hQ
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_ne E P Q hQ]
  have hwI : w ∈ intU F E := by
    refine mem_intU_of_forall_valued_afIso_eq_one fun Q => ?_
    by_cases hQP : Q = P
    · subst hQP
      rw [hwP]
      exact hb1
    · rw [hwQ Q hQP]
      exact map_one _

  set t : (AfE F E)ˣ := u * w⁻¹ with ht_def
  have hut : u = t * w := by rw [ht_def, inv_mul_cancel_right]
  have htI : t ∈ intU F E := Subgroup.mul_mem _ huI (Subgroup.inv_mem _ hwI)
  have hcomp : ∀ Q, afIso F E (t : AfE F E) Q * afIso F E (w : AfE F E) Q = afIso F E (u : AfE F E) Q := by
    intro Q
    have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (congrArg Units.val hut))
    simp only [Units.val_mul, map_mul] at e
    exact e.symm
  have hlt : ∀ Q, Valued.v (evP F Q ((t : AfE F E) - 1)) < 1 := by
    intro Q
    rw [map_sub, map_one]
    by_cases hQP : Q = P
    · subst hQP
      have e : (evP F Q (t : AfE F E) - 1) * algebraMap E (Q.adicCompletion E) (b : E) =
          evP F Q (u : AfE F E) - algebraMap E (Q.adicCompletion E) (b : E) := by
        rw [_root_.sub_mul, one_mul]
        show afIso F E (t : AfE F E) Q * algebraMap E (Q.adicCompletion E) (b : E) - _ = afIso F E (u : AfE F E) Q - _
        rw [← hwP, hcomp]
      have e2 := congrArg Valued.v e
      rw [map_mul, hb1, mul_one] at e2
      rw [e2]
      exact hP
    · have e : evP F Q (t : AfE F E) = evP F Q (u : AfE F E) := by
        show afIso F E (t : AfE F E) Q = afIso F E (u : AfE F E) Q
        rw [← hcomp, hwQ Q hQP, mul_one]
      rw [e]
      exact hQ Q hQP
  have ht1 : ξ.1 (toIdl F E t) = 1 := map_toIdl_eq_one ht htI fun Q _ => le_exp_neg_one (hlt Q)
  have hσt : σ ((μ t : Kˣ) : K) = 1 := by
    rw [← h.apply (toIdl F E t) t (toIdl_snd t).symm, ht1]
    rfl
  have hσw : σ ((μ w : Kˣ) : K) = ((ξ.1 a : ℂˣ) : ℂ) := (h.apply a w (afIso_finAf F E a)).symm
  rw [hut, map_mul, Units.val_mul, map_mul, hσt, one_mul, hσw]
  rfl
end GlobalTheory.NormOneUnit
