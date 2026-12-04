-- Prove2me | solution 1 for GlobalTheory.Mem.DatHecke.prod_chi_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:58.286799+00:00
-- url     : https://prove2.me/submissions/442af760-fef8-4813-8791-4a3353fa859f

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberFieldStatement
import Definitions.hex_e7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValuesStatement
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissibleStatement
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuProdtameeqone
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Theorems.hex_9c.hex_84.Thm_GlobalTheory_Mem_DatHecke_mem_vG
import Theorems.hex_37.hex_a5.Thm_GlobalTheory_Mem_DatHecke_mem_vGs
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_Mem_DatHecke_g_mem_of_mem_vG
import Theorems.hex_d9.hex_e1.Thm_GlobalTheory_Mem_DatHecke_not_mem_both
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0c.hex_a4.Thm_Formalism_HC_HostRaw_finrank_K
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2c.hex_21.Thm_Formalism_L2_Col_Primes_PiGCong_g_cong
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_02.hex_0f.Thm_GlobalTheory_Mem_EtaExt_exists_under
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_3b.hex_0c.Thm_UpperTheory_HF_Formalism_HC_HostAx_prod_tame_eq_one
import Theorems.hex_48.hex_cc.Thm_UpperTheory_HF_Formalism_HC_HostAx_splitsC_facts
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
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open UpperTheory.HF
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
noncomputable section
namespace GlobalTheory.Mem.DatHecke
open Formalism.L2.Host (HChar embPsi)
open GlobalTheory.Mem.Chr (ConjPl CMData)
section Host
variable {R : Ranks} (H : Host R)
end Host
section PrimesOk
variable {X : Fields} {Pr : Primes X}
end PrimesOk
private theorem span_isMaximal {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {a b : 𝓞 K} (hab : a * b = (p : 𝓞 K)) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    b ≠ 0 ∧ (Ideal.span {b}).IsMaximal := by
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp0)
  have h1 : Ideal.absNorm (Ideal.span {a}) * Ideal.absNorm (Ideal.span {b}) = p ^ 2 := by
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hab, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK]
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ h1)
  have hN : Ideal.absNorm (Ideal.span {b}) = p := by
    interval_cases k
    · rw [pow_zero, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at hk'
      exact absurd hk' hb
    · rw [hk', pow_one]
    · rw [hk', mul_eq_right₀ (pow_ne_zero _ hp.ne_zero), Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at h1
      exact absurd h1 ha
  have hP : (Ideal.span {b}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hN]; exact hp)
  exact ⟨hb0, hP.isMaximal (by rwa [Ne, Ideal.span_singleton_eq_bot])⟩
private theorem exists_under (B : Base) (X : PreX B.toPre) (i : Fin 2) (hne : ((B.primes X).vG i).Nonempty) :
    ∃ Q : HeightOneSpectrum (𝓞 B.host.K), ((B.host.g i : ℕ) : 𝓞 B.host.K) ∈ Q.asIdeal ∧
      ∀ w : HeightOneSpectrum (𝓞 B.host.E), w ∈ (B.primes X).vG i ↔ w.under (𝓞 B.host.K) = Q := by
  have hP := (GlobalTheory.BasePrimes.primes_ok B X).1
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀' := (mem_vG hP i w₀).1 hw₀
  have hn : X.piG i * B.fields.conjO (X.piG i) = ((B.host.g i : ℕ) : 𝓞 B.host.E) := hP.piG_norm i
  have hg0 : ((B.host.g i : ℕ) : 𝓞 B.host.E) ≠ 0 := by exact_mod_cast (B.host.g_prime i).ne_zero
  have ha0 : ((X.piG i : 𝓞 B.host.E) : B.host.E) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.2 (left_ne_zero_of_mul (hn ▸ hg0))
  have hbK : ((B.fields.conjO (X.piG i) : 𝓞 B.host.E) : B.host.E) ∈ B.host.K := by
    have e : ((B.fields.conjO (X.piG i) : 𝓞 B.host.E) : B.host.E)
        = ((X.piG i : 𝓞 B.host.E) : B.host.E)⁻¹ * ((B.host.g i : ℕ) : B.host.E) := by
      rw [B.fields_conjO_coe, ← X.piG_norm i, inv_mul_cancel_left₀ ha0]
    rw [e]
    exact mul_mem (inv_mem (X.piG_K i)) (natCast_mem _ _)
  have lift : ∀ x : 𝓞 B.host.E, (x : B.host.E) ∈ B.host.K →
      ∃ y : 𝓞 B.host.K, algebraMap (𝓞 B.host.K) (𝓞 B.host.E) y = x := fun x hx =>
    ⟨⟨⟨x, hx⟩, (isIntegral_algebraMap_iff (algebraMap B.host.K B.host.E).injective).1 x.isIntegral_coe⟩,
      RingOfIntegers.ext rfl⟩
  obtain ⟨a, ha⟩ := lift _ (X.piG_K i)
  obtain ⟨b, hb⟩ := lift _ hbK
  have hab : a * b = ((B.host.g i : ℕ) : 𝓞 B.host.K) := by
    apply RingOfIntegers.algebraMap.injective B.host.K B.host.E
    rw [map_mul, ha, hb, hn, map_natCast]
  have hnu : ¬ IsUnit (B.fields.conjO (X.piG i)) := fun hu =>
    w₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hw₀' hu)
  obtain ⟨hb0, hmax⟩ := span_isMaximal B.host.finrank_K (B.host.g_prime i) hab
    (fun hu => hnu (by rw [← ha]; exact (hu.map _).map _)) (fun hu => hnu (by rw [← hb]; exact hu.map _))
  refine ⟨⟨Ideal.span {b}, hmax.isPrime, by rwa [Ne, Ideal.span_singleton_eq_bot]⟩, ?_, fun w => ?_⟩
  · rw [← hab]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)
  · have hm : w ∈ (B.primes X).vG i ↔ b ∈ (w.under (𝓞 B.host.K)).asIdeal := by
      rw [mem_vG hP i w]
      show B.fields.conjO (X.piG i) ∈ w.asIdeal ↔ algebraMap (𝓞 B.host.K) (𝓞 B.host.E) b ∈ w.asIdeal
      rw [hb]
    rw [hm]
    constructor
    · intro h
      exact HeightOneSpectrum.ext
        (hmax.eq_of_le (w.under (𝓞 B.host.K)).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h)).symm
    · intro h
      rw [h]
      exact Ideal.mem_span_singleton_self b
end GlobalTheory.Mem.DatHecke
end
end

set_option autoImplicit false
open UpperTheory.HF
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DatHecke
open Formalism.L2.Host (HChar embPsi)
open GlobalTheory.Mem.Chr (ConjPl CMData)
namespace GlobalTheory.Mem.DatHecke
theorem _root_.solution (B : Base) (X : PreX B.toPre) {m : ℕ} {Ch : Chars B.fields (B.primes X) m} (hC : Ch.Ok) (j : Fin m)
    (ζ : (𝓞 B.host.E)ˣ) (hζ : ∃ n : ℕ, 0 < n ∧ ((ζ : 𝓞 B.host.E) : B.host.E) ^ n = 1) :
    ∏ w : {w // w ∈ (B.primes X).vGs}, Ch.chi j w (Units.map (Ideal.Quotient.mk w.1.asIdeal).toMonoidHom ζ) = 1 := by
  classical
  have hP := (GlobalTheory.BasePrimes.primes_ok B X).1
  let σ : B.LLˣ →* ℂˣ := Units.map (B.embLL : B.LL →* ℂ)
  let θ : ∀ w : HeightOneSpectrum (𝓞 B.host.E), (𝓞 B.host.E ⧸ w.asIdeal)ˣ →* ℂˣ := fun w =>
    if h : w ∈ (B.primes X).vGs then σ.comp (Ch.chi j ⟨w, h⟩) else 1
  have hi : ∀ i, ∏ w ∈ (B.primes X).vG i, θ w (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) = 1 := by
    intro i
    rcases ((B.primes X).vG i).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.prod_empty]
    obtain ⟨Q, hQ, hmem⟩ := exists_under B X i hne
    obtain ⟨om, -, hom⟩ := hC.chi_om i
    have hS : (B.primes X).vG i = Formalism.L2.Host.aboveF (L := B.host.E) B.host.K Q := by
      ext w
      rw [hmem, Formalism.L2.Host.aboveF, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have hs := (B.host.splitsC_facts _ (B.host.g_prime i)).1 (hP.g_cong i)
    have key := B.host.prod_tame_eq_one _ (B.host.g_prime i) hs Q hQ ((σ.comp om) ^ (2 * (j.1 + 1))) θ
      (fun w hw a ha b hb => by
        rw [← hS] at hw
        have hw' : w ∈ (B.primes X).vGs := (mem_vGs (Pr := B.primes X) w).2 ⟨i, hw⟩
        have : NeZero (B.host.g i) := ⟨(B.host.g_prime i).ne_zero⟩
        have hg : ((B.host.g i : ℕ) : 𝓞 B.host.E ⧸ w.asIdeal) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
          exact g_mem_of_mem_vG hP hw
        have h1 := hom ⟨w, hw'⟩ hw j (ZMod.unitOfCoprime a ha) b (by
          rw [hb, map_natCast, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          conv_lhs => rw [← Nat.mod_add_div a (B.host.g i), Nat.cast_add, Nat.cast_mul, hg, zero_mul, add_zero])
        simp only [θ, dif_pos hw', MonoidHom.comp_apply, MonoidHom.pow_apply]
        rw [← map_pow]
        exact congrArg σ h1) ζ hζ
    rw [hS]
    exact key
  have hd : Disjoint ((B.primes X).vG 0) ((B.primes X).vG 1) := Finset.disjoint_left.2 fun w h0 h1 =>
    not_mem_both (Nat.Coprime.cast ((Nat.coprime_primes (hP.g_prime 0) (hP.g_prime 1)).2 hP.g_ne))
      (g_mem_of_mem_vG hP h0) (g_mem_of_mem_vG hP h1)
  have hall : ∏ w ∈ (B.primes X).vGs, θ w (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) = 1 := by
    have e : (B.primes X).vGs = (B.primes X).vG 0 ∪ (B.primes X).vG 1 := by
      ext w
      rw [mem_vGs, Fin.exists_fin_two, Finset.mem_union]
    rw [e, Finset.prod_union hd, hi 0, hi 1, mul_one]
  apply Units.map_injective (f := (B.embLL : B.LL →* ℂ)) B.embLL.injective
  rw [map_prod, map_one, ← hall, ← Finset.prod_coe_sort (B.primes X).vGs]
  exact Finset.prod_congr rfl fun w _ => by simp only [θ, dif_pos w.2]; rfl
end GlobalTheory.Mem.DatHecke
