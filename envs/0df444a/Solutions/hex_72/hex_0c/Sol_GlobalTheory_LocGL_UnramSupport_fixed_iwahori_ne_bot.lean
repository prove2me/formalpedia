-- Prove2me | solution 1 for GlobalTheory.LocGL.UnramSupport.fixed_iwahori_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:09:11.441745+00:00
-- url     : https://prove2.me/submissions/aff122d1-923e-4e9c-803b-2e2c2bd8637a

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Theorems.hex_a9.hex_c8.Thm_GlobalTheory_LocGL_UnramSupport_exists_uniformizer
import Theorems.hex_ec.hex_94.Thm_GlobalTheory_LocGL_UnramSupport_exists_monomial_of_count_zero
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_LocGL_UnramSupport_hasSupport_of_monomial
import Theorems.hex_8c.hex_d3.Thm_GlobalTheory_LocGL_UnramSupport_exists_wordMult_segment_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_49.hex_f5.Thm_GlobalTheory_LocGL_IrrGL_ofChar_inj
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_LocGL_SupportRing_pc_zero
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_70.hex_81.Thm_GlobalTheory_Published_BorelCasselman_holds
import Theorems.hex_d0.hex_59.Thm_GlobalTheory_SmGL_Exponents_Realised_effective
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_SmGL_Exponents_Realised_monomial
import Theorems.hex_65.hex_6d.Thm_GlobalTheory_SmGL_Exponents_isLyndon_segWord
import Theorems.hex_87.hex_e7.Thm_GlobalTheory_SmGL_Exponents_norm_absPow_one_lt
import Theorems.hex_20.hex_e1.Thm_GlobalTheory_SmGL_Exponents_segWord_inj
import Theorems.hex_08.hex_7e.Thm_GlobalTheory_SmGL_Exponents_wordMult_congr
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_SmGL_Exponents_wordMult_segment
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_SmGL_Segment_mem_carrier
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_SmGL_Segment_mem_ms
import Theorems.hex_b1.hex_e0.Thm_GlobalTheory_SmGL_UnramFixed_jhMult_jacB_eq_expMult
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_SmGL_clsGL_irr
import Theorems.hex_e6.hex_a2.Thm_GlobalTheory_SmGL_eq_unrChar
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.SupportRing.pc_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL.Exponents GlobalTheory.SmGL.Segment
namespace GlobalTheory.LocGL.UnramSupport
theorem _root_.solution : GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.ZelevinskyPolynomialRing →
    GlobalTheory.Published.BernsteinZelevinskyFiniteness →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsSmooth π → π.IsIrreducible → (∀ s : Multiset (IrrGL k), HasSupport π s → ∀ y ∈ s, y.IsUnramChar) →
      fixed π (iwahori k (Fin n)) ≠ ⊥ := by
  intro hG hZ hB k _ _ _ _ n V _ _ π hs hi hsupp
  classical
  obtain ⟨Z, Ψ, hS, hΨ, hX⟩ := hZ k
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer k
  let _ : LinearOrder ℂˣ := modArgOrder
  have hword : ∃ w, wordMult π w ≠ 0 := by
    by_contra hw0
    push Not at hw0
    set U : Set (Segment k) := {Δ | ∃ (z : ℂˣ) (l : ℕ) (hl : 0 < l),
      Δ = Segment.ofChar (unrChar k z) (isSmoothChar_of_isUnram (isUnram_unrChar k z)) l hl} with hUdef
    have hfirst : ∀ Δ ∈ U, ∃ (z : ℂˣ) (l : ℕ), 0 < l ∧
        Δ.first = IrrGL.ofChar (unrChar k z) (isSmoothChar_of_isUnram (isUnram_unrChar k z)) ∧
        Δ.len = l ∧ ∀ w, wordMult (Z Δ).rep.ρ w =
          (({segWord (absPow k 1 ϖ) z l} : Multiset (List ℂˣ)).count w : ℕ∞) := by
      intro Δ hΔ
      rcases wordMult_segment hϖ hS Δ with ⟨z, l, hl, rfl, h⟩ | h
      · exact ⟨z, l, hl, rfl, rfl, h⟩
      · obtain ⟨z, l, hl, rfl⟩ := hΔ
        obtain ⟨w, hw⟩ := exists_wordMult_segment_ne hS hϖ z hl
        exact absurd (h w) hw
    have hzero : ∀ Δ ∉ U, ∀ w, wordMult (Z Δ).rep.ρ w = 0 := by
      intro Δ hΔ
      rcases wordMult_segment hϖ hS Δ with ⟨z, l, hl, rfl, -⟩ | h
      · exact absurd ⟨z, l, hl, rfl⟩ hΔ
      · exact h
    choose! zf lf hlpos hfst hlen hcount using hfirst
    let ℓ : Segment k → List ℂˣ := fun Δ => segWord (absPow k 1 ϖ) (zf Δ) (lf Δ)
    let φ : Segment k → ShuffleAlgebra ℚ ℂˣ := fun Δ => if Δ ∈ U then ShuffleAlgebra.word ℚ (ℓ Δ) else 0
    have hinj : Set.InjOn ℓ U := by
      intro Δ hΔ Δ' hΔ' h
      obtain ⟨h1, h2⟩ := segWord_inj (hlpos Δ hΔ) h
      exact Segment.ext_first (by rw [hfst Δ hΔ, hfst Δ' hΔ', h1]) (by rw [hlen Δ hΔ, hlen Δ' hΔ', h2])
    have hUl : ∀ Δ ∈ U, IsLyndon (ℓ Δ) ∧ φ Δ = ShuffleAlgebra.word ℚ (ℓ Δ) := fun Δ hΔ =>
      ⟨isLyndon_segWord (norm_absPow_one_lt hϖ) _ (hlpos Δ hΔ), if_pos hΔ⟩
    have h0 : ∀ Δ ∉ U, φ Δ = 0 := fun Δ hΔ => if_neg hΔ
    have hXr : ∀ Δ, Realised Ψ (MvPolynomial.X Δ) (φ Δ) := by
      intro Δ
      have hfl : HasFiniteLength (Z Δ).rep.ρ := hasFiniteLength_of_isIrreducible (Z Δ).rep.irr
      refine ⟨Δ.len * Δ.d, (Z Δ).rep.V, _, _, (Z Δ).rep.ρ, hfl, (Z Δ).rep.smooth, ?_, ?_⟩
      · rw [clsGL_irr (Z Δ).rep hfl, (Z Δ).cl_rep, hX Δ]
      · by_cases hΔ : Δ ∈ U
        · refine ⟨{ℓ Δ}, hcount Δ hΔ, ?_⟩
          rw [Multiset.map_singleton, Multiset.sum_singleton]
          exact (if_pos hΔ).symm
        · refine ⟨0, fun w => by rw [hzero Δ hΔ w]; simp, ?_⟩
          rw [Multiset.map_zero, Multiset.sum_zero]
          exact (if_neg hΔ).symm
    have H : ∀ m : Segment k →₀ ℕ, 0 ≤ Ψ.symm (MvPolynomial.monomial m 1) ∧ ∃ s : Multiset (List ℂˣ),
        (∀ w, ((Ψ.symm (MvPolynomial.monomial m 1)).sum fun x a =>
          (a.toNat : ℕ∞) * wordMult x.2.rep.ρ w) = (s.count w : ℕ∞)) ∧
        (s.map (ShuffleAlgebra.word ℚ)).sum = m.prod fun Δ e => φ Δ ^ e := fun m =>
      (Realised.monomial (hG k).1 (hG k).2 hΨ hXr m).effective
    have hy : ∀ w, wordMult (IrrGL.of π hs hi).2.rep.ρ w = 0 := fun w =>
      (wordMult_congr (IrrGL.equivOf π hs hi) w).symm.trans (hw0 w)
    obtain ⟨m, ⟨Δ, hΔm, hΔU⟩, hm⟩ := exists_monomial_of_count_zero (IrrGL k) (Segment k) ℂˣ Ψ
      (fun x w => wordMult x.2.rep.ρ w) U ℓ φ hinj hUl h0 H _ hy
    have hsp := hasSupport_of_monomial hS hΨ hX hs hi m hm
    have hfm : Δ.first ∈ ∑ Δ ∈ m.support, m Δ • Δ.ms := by
      refine Multiset.mem_sum.2 ⟨Δ, hΔm, Multiset.mem_nsmul.2 ⟨Finsupp.mem_support_iff.1 hΔm, ?_⟩⟩
      rw [Segment.mem_ms, Segment.mem_carrier]
      exact ⟨0, Δ.len_pos, by simp⟩
    obtain ⟨μ, hμ, hμΔ⟩ := hsupp _ hsp _ hfm
    apply hΔU
    refine ⟨μ ϖ, Δ.len, Δ.len_pos, Segment.ext_first ?_ rfl⟩
    rw [hμΔ]
    exact IrrGL.ofChar_inj.2 (eq_unrChar hμ hϖ)
  intro hbot
  obtain ⟨w, hw⟩ := hword
  have hadm : IsAdmissible π := (hB k).1 (Fin n) V π hs hi
  have hbij := GlobalTheory.Published.BorelCasselman_holds k (Fin n) V π hadm
  have hsub : ∀ v : fixed (jacBU π) (torusO k (Fin n)), v = 0 := by
    intro v
    obtain ⟨u, rfl⟩ := hbij.2 v
    have hu : u = 0 := by
      have : (u : V) ∈ (⊥ : Submodule ℂ V) := by rw [← hbot]; exact u.2
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
    rw [hu, map_zero]
  unfold wordMult at hw
  split_ifs at hw with hlen
  · have hθ : ∀ t ∈ torusO k (Fin n), torusChar (fun i : Fin n => unrChar k (w.getD i 1)) t = 1 := by
      intro t ht
      rw [torusChar_apply]
      exact Finset.prod_eq_one fun i _ =>
        isUnram_unrChar k _ (t i) ((show ∀ i, valuation k (t i : k) = 1 from ht) i)
    rw [UnramFixed.jhMult_jacB_eq_expMult k n V π hs _ hθ] at hw
    unfold expMult at hw
    obtain ⟨S, f, hf⟩ := GlobalTheory.JHMult.jhMult_ne_zero_iff.1 hw
    obtain ⟨v, hv⟩ := hf 1
    have hv0 : v = 0 := Subtype.ext (hsub _)
    rw [hv0, map_zero] at hv
    exact zero_ne_one hv
  · exact hw rfl
end GlobalTheory.LocGL.UnramSupport
