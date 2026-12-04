-- Prove2me | solution 1 for GlobalTheory.AdmChars.exists_ray_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:12:56.627807+00:00
-- url     : https://prove2.me/submissions/6993839b-e9bd-460a-acd4-8d944203c9fe

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_AdmChars_genAway_of_eq
import Theorems.hex_b1.hex_ab.Thm_GlobalTheory_AdmChars_exists_genAway
import Theorems.hex_1f.hex_2f.Thm_GlobalTheory_AdmChars_exists_ideal_char
import Theorems.hex_79.hex_9f.Thm_GlobalTheory_AdmChars_mem_kummerGroup
import Theorems.hex_89.hex_36.Thm_GlobalTheory_AdmChars_normal_kummerGroup
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_AdmChars_isOpen_kummerGroup
import Theorems.hex_86.hex_ff.Thm_GlobalTheory_AdmChars_ine_le_kummerGroup
import Theorems.hex_8b.hex_c3.Thm_GlobalTheory_AdmChars_exists_residue_char
import Theorems.hex_9e.hex_12.Thm_GlobalTheory_AdmChars_dec_le_ker
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_46.hex_29.Thm_GlobalTheory_Published_exists_idealsPrimeTo_eq_span
import Theorems.hex_a2.hex_df.Thm_GlobalTheory_QNorm_sUnits_fg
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
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable (E Ω)
namespace GlobalTheory.AdmChars
theorem _root_.solution (hArt : GlobalTheory.Published.RayCharacterArtin) {N : ℕ} (hN0 : N ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 E))) (hT : ∀ v ∈ T, (N : 𝓞 E) ∉ v.asIdeal) :
    ∃ (H : Subgroup (G E Ω)) (S : Finset (HeightOneSpectrum (𝓞 E))), IsOpen (H : Set (G E Ω)) ∧ H.Normal ∧
      (∀ v ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A v → Ine (F := E) A ≤ H) ∧
      ∀ P, P ∉ S → ∀ A₀ : ValuationSubring Ω, IsPlaceOver A₀ P → Dec (F := E) A₀ ≤ H →
        ∃ χ : G E Ω →* Multiplicative (ZMod N), IsOpen (χ.ker : Set (G E Ω)) ∧
          (∀ v : HeightOneSpectrum (𝓞 E), (N : 𝓞 E) ∈ v.asIdeal → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
            ∀ σ ∈ Dec (F := E) A, χ σ = 1) ∧
          (∀ v, v ≠ P → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, χ σ = 1) ∧
          ∀ A : ValuationSubring Ω, IsPlaceOver A P → ∀ c, ∃ σ ∈ Ine (F := E) A, χ σ = c := by
  classical
  obtain ⟨S₀, hS₀, hgen₀⟩ := exists_genAway T
  have hfin := Ideal.finite_factors (I := Ideal.span {(N : 𝓞 E)}) (by simpa using hN0)
  let S := S₀ ∪ hfin.toFinset
  have hNS : ∀ v : HeightOneSpectrum (𝓞 E), (N : 𝓞 E) ∈ v.asIdeal → v ∈ S := fun v hv =>
    Finset.mem_union_right _ (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 hv))
  have hTS : ∀ v ∈ T, v ∉ S := fun v hv h => by
    rcases Finset.mem_union.1 h with h | h
    · exact hS₀ v h hv
    · exact hT v hv (Ideal.dvd_span_singleton.1 (hfin.mem_toFinset.1 h))
  have hgen : ∀ J, ∃ α, GenAway S J α := fun J =>
    (hgen₀ J).imp fun α h v hv => h v fun h' => hv (Finset.mem_union_left _ h')
  obtain ⟨U, hU, hUf⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 (sUnits_fg E S))
  refine ⟨kummerGroup Ω N (insert 1 U), S, isOpen_kummerGroup hN0 (hUf.insert 1), normal_kummerGroup _ _,
    fun v hv A hA => ine_le_kummerGroup (hT v hv) ?_ hA, fun P hP A₀ hA₀ hD => ?_⟩
  · rintro u (rfl | hu)
    · simp
    · exact (hU ▸ Subgroup.subset_closure hu : u ∈ sUnits E S) v (hTS v hv)
  obtain ⟨σ₀, hσ₀⟩ := exists_isFrob hA₀
  have hfix := mem_kummerGroup.1 (hD hσ₀.1)
  obtain ⟨ω, hω1, hω2, hω3⟩ := exists_residue_char (fun h => hP (hNS P h)) hA₀ hσ₀
    fun y hy => hfix y ⟨1, Set.mem_insert _ _, by simpa using hy⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  obtain ⟨f, hf⟩ := exists_ideal_char hgen ω (by
    rw [← hU, Subgroup.closure_le]
    intro u hu
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω (u : E)) (Nat.pos_of_ne_zero hN0)
    exact hω1 u y hy (hfix y ⟨u, Set.mem_insert_of_mem _ hu, hy⟩))
  have hf' : ∀ (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (α : Eˣ) (x : 𝓞 E), (α : E) = x →
      (J : FractionalIdeal (𝓞 E)⁰ E) = (Ideal.span {x} : Ideal (𝓞 E)) → f J = ω α := fun J α x e hJ =>
    hf J α (genAway_of_eq S (by rw [hJ, e, FractionalIdeal.coeIdeal_span_singleton]))
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := hArt E Ω P.asIdeal P.ne_bot _ (f.comp (idealsPrimeTo P.asIdeal).subtype)
    fun x J hx hJ => (hf' J.1 (Units.mk0 _ (GlobalTheory.RayChar.ne_zero_of_eq_span hJ)) x rfl hJ).trans (hω2 _ x rfl hx)
  have hnd : ∀ v : HeightOneSpectrum (𝓞 E), v ≠ P → ¬ v.asIdeal ∣ P.asIdeal := fun v hv h =>
    hv (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd h)).symm)
  refine ⟨χ, h1, fun v hv A hA => ?_, fun v hv => h2 v (hnd v hv), fun A hA c => ?_⟩
  · have hvS := hNS v hv
    have hvP : v ≠ P := by rintro rfl; exact hP hvS
    refine dec_le_ker h1 hA (h2 v (hnd v hvP) A hA) fun σ hσ => ?_
    rw [h3 v (hnd v hvP) A hA σ hσ, ← map_one ω]
    refine hf _ 1 fun w hw => ?_
    change _ = exp (-FractionalIdeal.count E w (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E))
    rw [FractionalIdeal.count_maximal_coprime E w (by rintro rfl; exact hw hvS)]
    simp
  · obtain ⟨α, x, e, hx, rfl⟩ := hω3 c
    have hd : P.asIdeal = P.asIdeal ^ 1 * ⊤ := by simp
    obtain ⟨J, hJ⟩ := GlobalTheory.Published.exists_idealsPrimeTo_eq_span hd hx Submodule.mem_top
    exact (h4 P 1 ⊤ hd (fun h => P.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))) A hA _).2
      ⟨x, J, hx, Submodule.mem_top, hJ, hf' J.1 α x e hJ⟩
end GlobalTheory.AdmChars
