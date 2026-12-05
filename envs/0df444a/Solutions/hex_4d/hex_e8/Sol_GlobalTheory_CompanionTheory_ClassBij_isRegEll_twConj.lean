-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ClassBij.isRegEll_twConj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:32:31.25927+00:00
-- url     : https://prove2.me/submissions/e32e7113-13bd-4b8a-a4a0-0906822866f3

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjugateEquivalence
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CompanionTheory_ClassBij_charpoly_nrm_twConj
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
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj TwConjugate)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClassBij
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (g d : GL (Fin n) E) : IsRegEll (twConj (thetaE E n) g d) ↔ IsRegEll d := by
  simp only [PositivityTheory.Rg.BcB.IsRegEll, PositivityTheory.Rg.BcB.IsRegD, charpoly_nrm_twConj]
