-- Prove2me | solution 1 for CompanionTheory.Groth.tri_msupp_of_inShW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:51.769957+00:00
-- url     : https://prove2.me/submissions/668ae71c-b68d-4c54-8ce1-be0048fd0213

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_65.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WordOccursOfSubquotientImports
import Definitions.hex_01.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedWordLettersCuspidalStatement
import Definitions.hex_c3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEqStatement
import Definitions.hex_94.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShufflePermFlattenStatement
import Definitions.hex_17.hex_a3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriCoeFlattenDecW
import Theorems.hex_17.hex_1d.Thm_CompanionTheory_Groth_tri_coe_flatten_decW
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_14.hex_8a.Thm_GlobalTheory_T_perm_flatten_of_shuffle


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
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Groth
theorem _root_.solution {𝔪 : Multiset (Segment k)} {w : List (IrrGL k)} (H : InShW 𝔪 w) :
    msupp 𝔪 = (w : Multiset (IrrGL k)) := by
  obtain ⟨L, rfl, hS⟩ := H
  rw [msupp, ← tri_coe_flatten_decW]
  exact (Multiset.coe_eq_coe.2 (GlobalTheory.T.perm_flatten_of_shuffle _ _ hS)).symm
end CompanionTheory.Groth
