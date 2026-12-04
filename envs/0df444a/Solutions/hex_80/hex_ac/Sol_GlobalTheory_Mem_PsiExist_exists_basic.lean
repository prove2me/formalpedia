-- Prove2me | solution 1 for GlobalTheory.Mem.PsiExist.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:35.214173+00:00
-- url     : https://prove2.me/submissions/9296975c-fa56-4021-ad42-45daed85c931

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Theorems.hex_45.hex_f4.Thm_GlobalTheory_Mem_PsiExist_loc_pow
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_Mem_PsiExist_exists_char_of_dvd
import Theorems.hex_71.hex_e2.Thm_GlobalTheory_Mem_PsiExist_exists_place_over
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2d.hex_47.Thm_Formalism_HC_HostRaw_isMu_iff
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_64.hex_b4.Thm_Formalism_HC_HostRaw_w_pos
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_68.hex_1b.Thm_GlobalTheory_Mem_Chr_AntiExist_exists_hecke_trivOn
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_Mem_Chr_splitsC_main
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
namespace GlobalTheory.Mem.PsiExist
section General
variable {L : Type} [Field L] [NumberField L]
private theorem exists_residue_char_pow (v : HeightOneSpectrum (𝓞 L)) {p l W : ℕ}
    (hp : p.Prime) (hl : l ≠ 0) (hW : W ≠ 0) (hpl : W * l ∣ p - 1) (hv : Ideal.absNorm v.asIdeal = p) :
    ∃ θ : (𝓞 L ⧸ v.asIdeal)ˣ →* ℂˣ, (∀ x, x ^ W = 1 → θ x = 1) ∧ ∀ n : ℕ, θ ^ n = 1 ↔ l ∣ n := by
  have hc : Nat.card (𝓞 L ⧸ v.asIdeal) = p := by
    rw [← hv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 L ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero)
  have := v.isPrime
  have : IsCyclic (𝓞 L ⧸ v.asIdeal)ˣ := inferInstance
  have hmax := v.isMaximal
  have hu : Nat.card (𝓞 L ⧸ v.asIdeal)ˣ = p - 1 := by
    let _ := Ideal.Quotient.field v.asIdeal
    rw [← hc]
    exact Nat.card_units _
  obtain ⟨θ, hθ⟩ := exists_char_of_dvd (G := (𝓞 L ⧸ v.asIdeal)ˣ) (m := W * l)
    (mul_ne_zero hW hl) (by rw [hu]; exact hpl)
  refine ⟨θ ^ W, fun x hx => ?_, fun n => ?_⟩
  · rw [MonoidHom.pow_apply, ← map_pow, hx, map_one]
  · rw [← pow_mul, hθ, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hW)]
end General
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
end GlobalTheory.Mem.PsiExist
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiExist
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
open Classical
namespace GlobalTheory.Mem.PsiExist
theorem _root_.solution {l q : ℕ} (hl : l ≠ 0) (hq : q.Prime) (hql : H.w * l ∣ q - 1) (hs : SplitsC H.E q) :
    ∃ χ : HChar H.E, χ.TrivOn H.F ∧ (∀ k, χ.inf k = 1) ∧ (∀ v, χ.TameAt v) ∧ (∀ v, ¬ OverP H q v → χ.UnrAt v) ∧
      (∀ v, (χ ^ l).UnrAt v) ∧ ∃ w, OverP H q w ∧ ∀ n : ℕ, (χ ^ n).UnrAt w → l ∣ n := by
  obtain ⟨c, hc, hcm, -⟩ := GlobalTheory.Mem.HostCM.host_cm R H
  have hce : c.toRingEquiv = H.conj.toRingEquiv := RingEquiv.ext hc
  have hsp := GlobalTheory.Mem.Chr.splitsC_main R H q hq hs
  obtain ⟨w, hw⟩ := exists_place_over H.E hq
  have hQ : ((q : ℕ) : 𝓞 H.K) ∈ (w.under (𝓞 H.K)).asIdeal := by
    show algebraMap (𝓞 H.K) (𝓞 H.E) ((q : ℕ) : 𝓞 H.K) ∈ w.asIdeal
    rwa [map_natCast]
  have hθ : ∀ v : HeightOneSpectrum (𝓞 H.E), ∃ θ : (𝓞 H.E ⧸ v.asIdeal)ˣ →* ℂˣ, (∀ x, x ^ H.w = 1 → θ x = 1) ∧
      (OverP H q v → ∀ n : ℕ, θ ^ n = 1 ↔ l ∣ n) := by
    intro v
    by_cases h : OverP H q v
    · obtain ⟨θ, h1, h2⟩ := exists_residue_char_pow v hq hl H.w_pos.ne' hql (hsp v h).1
      exact ⟨θ, h1, fun _ => h2⟩
    · exact ⟨1, fun _ _ => rfl, fun h' => absurd h' h⟩
  choose θ hθ1 hθ2 using hθ
  obtain ⟨χ, -, ht, hi, htame, hunr, -, hord⟩ :=
    GlobalTheory.Mem.Chr.AntiExist.exists_hecke_trivOn H.F H.E c (R.Psi) (embPsi H) hcm (fun _ => 0) {w} θ
    (by
      intro w1 hw1 w' hcj hw'
      rw [Finset.mem_singleton] at hw1 hw'
      subst hw1 hw'
      rw [hce] at hcj
      exact ((hsp _ hw).2.2.2 _ hQ _ hcj).2.1 rfl rfl)
    (by
      intro ζ hζ
      have h1 : ζ ^ H.w = 1 := by
        have h0 : ((ζ : 𝓞 H.E) : H.E) ^ H.w = 1 := (H.isMu_iff _).1 hζ
        apply Units.ext
        apply RingOfIntegers.ext
        simpa using h0
      have h2 : θ w (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) = 1 :=
        hθ1 w _ (by rw [← map_pow, h1, map_one])
      simp only [neg_zero, zpow_zero, Finset.prod_const_one, one_mul, Finset.prod_singleton]
      rw [h2]
      rfl)
  obtain ⟨hord1, hord2⟩ := forall_and.1 (hord w (Finset.mem_singleton_self w))
  refine ⟨χ, ht, fun k => ?_, htame, fun v hv => hunr v (fun h => hv ?_) fun w1 hw1 hcj => hv ?_, fun v => ?_,
    w, hw, fun n hn => (hθ2 w hw n).1 ((hord1 n).1 hn)⟩
  · apply Units.ext
    rw [hi k]
    simp
  · rw [Finset.mem_singleton.1 h]
    exact hw
  · rw [Finset.mem_singleton.1 hw1, hce] at hcj
    exact ((hsp w hw).2.2.2 _ hQ v hcj).1
  · by_cases h1 : v = w
    · subst h1
      exact (hord1 l).2 ((hθ2 _ hw l).2 dvd_rfl)
    · by_cases h2 : ConjPl c.toRingEquiv w v
      · exact (hord2 l v h2).2 ((hθ2 _ hw l).2 dvd_rfl)
      · intro x hx
        rw [loc_pow, hunr v (fun h => h1 (Finset.mem_singleton.1 h))
          (fun w1 hw1 => by rwa [Finset.mem_singleton.1 hw1]) x hx, one_pow]
end GlobalTheory.Mem.PsiExist
