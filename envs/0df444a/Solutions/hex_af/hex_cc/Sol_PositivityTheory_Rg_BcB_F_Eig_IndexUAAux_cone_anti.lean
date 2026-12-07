-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.cone_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:40.879537+00:00
-- url     : https://prove2.me/submissions/24409027-4b99-44da-8a0e-72fedd7074fe

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution {m : ℕ} {l : Fin m → ℤ} (hl : Cone l) {i j : Fin m} (h : i ≤ j) : l j ≤ l i := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (j : ℕ) = i + k := ⟨j - i, by have := Fin.le_def.1 h; omega⟩
  induction k generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    exact le_of_eq (congrArg l hji)
  | succ k ih =>
    have hj1 : (j : ℕ) - 1 < m := by omega
    have h1 : 2 ≤ l ⟨(j : ℕ) - 1, hj1⟩ - l j := hl.1 ⟨(j : ℕ) - 1, hj1⟩ j (by show (j : ℕ) = (j : ℕ) - 1 + 1; omega)
    have h2 : l ⟨(j : ℕ) - 1, hj1⟩ ≤ l i :=
      ih (Fin.le_def.2 (by show (i : ℕ) ≤ (j : ℕ) - 1; omega)) (by show (j : ℕ) - 1 = (i : ℕ) + k; omega)
    linarith
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
