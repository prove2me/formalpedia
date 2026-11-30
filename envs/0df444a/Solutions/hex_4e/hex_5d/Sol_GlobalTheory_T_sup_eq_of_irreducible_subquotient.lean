-- Prove2me | solution 1 for GlobalTheory.T.sup_eq_of_irreducible_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:44.351244+00:00
-- url     : https://prove2.me/submissions/d9babbcf-83a7-4116-b5a6-20d76cca428d

import Mathlib
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotient
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupEqOfIrreducibleSubquotientStatement
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_GenCore_sup_eq_of_isIrreducible_subQuot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (A B E : Subrepresentation ρ), B ≤ A → (subQuot A B).IsIrreducible → E ≤ A → ¬ E ≤ B → E ⊔ B = A := by
  first | exact @GlobalTheory.CompanionTheory.GenCore.sup_eq_of_isIrreducible_subQuot | exact GlobalTheory.CompanionTheory.GenCore.sup_eq_of_isIrreducible_subQuot | (intros; apply GlobalTheory.CompanionTheory.GenCore.sup_eq_of_isIrreducible_subQuot <;> assumption)
end _root_.GlobalTheory.T
