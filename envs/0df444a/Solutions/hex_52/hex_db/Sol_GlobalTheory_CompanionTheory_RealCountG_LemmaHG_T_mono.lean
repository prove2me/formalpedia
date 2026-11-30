-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.T_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:06:46.536133+00:00
-- url     : https://prove2.me/submissions/510f8ec2-bdf8-460e-a5ce-154fd728b40f

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (n : ℕ) (f : ℕ → ℕ) (H : ∀ i, i + 1 < n → f i < f (i + 1) ∨ f (i + 1) + 1 = f i)
    (i j : ℕ) (hij : i ≤ j) : j < n → f i + i ≤ f j + j := by
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hj ih =>
    intro hn
    have := ih (by omega)
    rcases H j hn with h | h <;> omega
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
