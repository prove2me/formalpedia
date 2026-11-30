-- Prove2me | solution 1 for GlobalTheory.T.kernel_multiplier_on_eigenfunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:00.872133+00:00
-- url     : https://prove2.me/submissions/e4886d04-925e-4c8b-bd87-b56c69f8a400

import Mathlib
import Definitions.hex_ca.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunction
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_cf.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunctionStatement
import Theorems.hex_2b.hex_a2.Thm_GlobalTheory_CompanionTheory_WaveMult_act_eq_val_of_isMult


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LgFacts → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (k : Mat n → (E.V →L[ℂ] E.V)) (val : Inf n → ℂ) (T : ℝ), IsMult μ E k val T → ∀ χ, ∀ f ∈ CE E, IsEig χ f → ∀ x ∈ GLs n, act μ E k f x = val χ • f x := by
  first | exact @GlobalTheory.CompanionTheory.WaveMult.act_eq_val_of_isMult | exact GlobalTheory.CompanionTheory.WaveMult.act_eq_val_of_isMult | (intros; apply GlobalTheory.CompanionTheory.WaveMult.act_eq_val_of_isMult <;> assumption)
end _root_.GlobalTheory.T
