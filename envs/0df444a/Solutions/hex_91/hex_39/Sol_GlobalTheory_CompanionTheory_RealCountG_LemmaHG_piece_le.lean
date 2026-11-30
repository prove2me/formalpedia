-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.piece_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:15:11.28736+00:00
-- url     : https://prove2.me/submissions/5b4c68b9-ecea-4b1a-824c-9a9aea6b7bb6

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_f0.hex_ed.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_sum_shift_nat
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_le_top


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
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (A : Finset ℕ) (p q : ℕ) (hA : ∀ a ∈ A, a < q) :
    ∑ a ∈ A, (a : ℝ) + ∑ i ∈ Finset.range A.card, ((p : ℝ) + i) ≤ A.card * ((p : ℝ) + q - 1) := by
  have h1 := sum_le_top A q hA
  have h2 := sum_shift_nat A.card p
  nlinarith
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
