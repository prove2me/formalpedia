-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.step_torus_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:51.82815+00:00
-- url     : https://prove2.me/submissions/35393a36-0ecc-4d70-a63d-1ad581c115a5

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplitting
import Definitions.hex_9e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctionalStatement
import Definitions.hex_fb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMapStatement
import Definitions.hex_7f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecompStatement
import Definitions.hex_f1.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompactStatement
import Definitions.hex_14.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegralStatement
import Definitions.hex_6c.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShiftStatement
import Definitions.hex_0d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConjStatement
import Definitions.hex_09.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReduction
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_T_reflection_root_diagonal_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n) (χ : Fin (n / 2) → ℂˣ) (i j : Fin (n / 2))
    (hi : i.val = a) (hj : j.val = a + 1) (t : GU σ n) (ht : IsDiagM (t : GL (Fin n) L)) :
    ∃ c : L, c ≠ 0 ∧ ∃ t' : GU σ n, IsBorelU t' ∧
      (∀ x : L, sR σ hU.1 a h * uR σ hU.1 a h x * t = t' * (sR σ hU.1 a h * uR σ hU.1 a h (c * x))) ∧
      chiDeltaU q (fun k => (χ k : ℂ)) t' * (q : ℂ) ^ (2 * ordL c) =
        chiDeltaU q (fun k => ((χ ∘ Equiv.swap i j) k : ℂ)) t :=
  GlobalTheory.T.reflection_root_diagonal_conj L ϖ σ q n hU a h χ i j hi hj t ht
end GlobalTheory.CompanionTheory.SwapRoot
