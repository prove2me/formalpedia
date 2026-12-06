-- Prove2me | solution 1 for PositivityTheory.Groth.GrothendieckPhiBijection.coe_eq_msupp_of_inShW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:47.27729+00:00
-- url     : https://prove2.me/submissions/a0ea9d19-4d9d-4d7c-8acb-261b160b4c1f

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_71.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjectiveStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_b5.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PhiZAux
import Theorems.hex_44.hex_c3.Thm_PositivityTheory_Groth_GrothendieckPhiBijection_shuffle_perm
import Theorems.hex_4f.hex_54.Thm_PositivityTheory_Groth_GrothendieckPhiBijection_coe_flatten_decW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.GrothendieckPhiBijection
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Groth.GrothendieckPhiBijection
theorem _root_.solution {𝔫 : Multiset (Segment k)} {w : List (IrrGL k)} (h : InShW 𝔫 w) :
    (w : Multiset (IrrGL k)) = msupp 𝔫 := by
  obtain ⟨L, rfl, hL⟩ := h
  rw [Multiset.coe_eq_coe.2 (shuffle_perm hL), coe_flatten_decW]
end PositivityTheory.Groth.GrothendieckPhiBijection
