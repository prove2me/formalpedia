-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.eigSum_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:48:08.468041+00:00
-- url     : https://prove2.me/submissions/bc6f8591-a27c-4c92-930c-044f4e2d7f1b

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_le
import Theorems.hex_d0.hex_df.Thm_GlobalTheory_CompanionTheory_NonEll_iSup_eigen
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NonEll
theorem _root_.solution (D : GL (Fin n) ℂ) (hs : (nrmC D).val.charpoly.Separable) {P Q : ℂ → Prop}
    (h : ∀ μ, P μ ∨ Q μ) : eigSum D P ⊔ eigSum D Q = ⊤ := by
  rw [eq_top_iff, ← iSup_eigen D hs]
  refine iSup_le fun μ => ?_
  rcases h μ with h | h
  · exact (eigen_le D h).trans le_sup_left
  · exact (eigen_le D h).trans le_sup_right
end GlobalTheory.CompanionTheory.NonEll
