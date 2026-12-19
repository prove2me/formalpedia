-- Prove2me | solution 1 for PositivityTheory.Groth.tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:33:27.96902+00:00
-- url     : https://prove2.me/submissions/85d1be34-43af-444b-93b5-c0d7e5f0c68b

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_01.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedWordLettersCuspidalStatement
import Definitions.hex_c3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEqStatement
import Definitions.hex_8e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightSquareLengthLtStatement
import Definitions.hex_94.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShufflePermFlattenStatement
import Definitions.hex_fc.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriCoeFlattenDecW
import Theorems.hex_fb.hex_60.Thm_PositivityTheory_Groth_tri_msupp_of_inShW
import Theorems.hex_39.hex_24.Thm_PositivityTheory_Groth_tri_msupp_wtW
import Theorems.hex_7e.hex_2f.Thm_PositivityTheory_Groth_tri_sqLen_map_toA
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8b.hex_1f.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toA
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_3f.hex_5e.Thm_GlobalTheory_CompanionTheory_ZcWords_aOrdered_of_isOrderedForm
import Theorems.hex_ec.hex_ae.Thm_GlobalTheory_CompanionTheory_ZcWords_coe_map_ofFn
import Theorems.hex_e3.hex_c9.Thm_GlobalTheory_CompanionTheory_ZcWords_inSh_of_inShW
import Theorems.hex_27.hex_58.Thm_GlobalTheory_CompanionTheory_ZcWords_sNu_aperiodic
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_CompanionTheory_ZcWords_sNu_injective
import Theorems.hex_9b.hex_fe.Thm_GlobalTheory_CompanionTheory_ZcWords_toA_injective
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_50.hex_5e.Thm_GlobalTheory_T_langlands_rep_ordered_word_occurs
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_T_ordered_word_letters_cuspidal
import Theorems.hex_9f.hex_4e.Thm_GlobalTheory_T_segment_product_word_in_shuffle
import Theorems.hex_91.hex_37.Thm_GlobalTheory_T_shuffle_weight_square_length_lt
import Theorems.hex_b4.hex_11.Thm_GlobalTheory_T_word_occurs_of_subquotient
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (c : Cls k) :
    Tri k := by
  intro 𝔪 𝔫 h x y hd hL hy hj
  obtain ⟨Δ, hΔ, hx⟩ := hL
  obtain ⟨h', x', hd', ⟨Γ, hΓ, _⟩, _⟩ := id hy
  have hadm := PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  have hw : Wd y.rep (wtW Γ) := GlobalTheory.T.langlands_rep_ordered_word_occurs hadm c.soc c.jac 𝔫 y.rep hy h' Γ hΓ
  have hsub : IsSubquotient y.rep (prodIrr x hd) := jhMult_ne_zero_iff.mp hj
  have hw2 : Wd (prodIrr x hd) (wtW Γ) := GlobalTheory.T.word_occurs_of_subquotient _ _ (isSmooth_prodIrr x hd) hsub _ hw
  have hsh : InShW (Multiset.map Δ Finset.univ.val) (wtW Γ) :=
    GlobalTheory.T.segment_product_word_in_shuffle hadm c.jac x hd Δ hx _ (GlobalTheory.T.ordered_word_letters_cuspidal Γ) hw2
  rw [hΔ.1] at hsh
  refine ⟨(tri_msupp_of_inShW hsh).trans (tri_msupp_wtW hΓ).symm, ?_⟩
  by_cases heq : 𝔪 = 𝔫
  · exact Or.inl heq
  · right
    have hne : Multiset.map toA 𝔪 ≠ ↑(List.map toA (List.ofFn Γ)) := by
      rw [GlobalTheory.CompanionTheory.ZcWords.coe_map_ofFn hΓ]
      exact fun e => heq (Multiset.map_injective GlobalTheory.CompanionTheory.ZcWords.toA_injective e)
    have hlt := GlobalTheory.T.shuffle_weight_square_length_lt sNu GlobalTheory.CompanionTheory.ZcWords.sNu_injective GlobalTheory.CompanionTheory.ZcWords.sNu_aperiodic
      (List.map toA (List.ofFn Γ)) (Multiset.map toA 𝔪) (GlobalTheory.CompanionTheory.ZcWords.aOrdered_of_isOrderedForm hΓ)
      (GlobalTheory.CompanionTheory.ZcWords.inSh_of_inShW hsh) hne
    rw [GlobalTheory.CompanionTheory.ZcWords.coe_map_ofFn hΓ, tri_sqLen_map_toA, tri_sqLen_map_toA] at hlt
    exact hlt
end PositivityTheory.Groth
