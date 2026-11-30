-- Prove2me | solution 1 for GlobalTheory.T.mollification_evaluation_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:34.546123+00:00
-- url     : https://prove2.me/submissions/523e4762-dc32-4c02-a3bf-8771218990ff

import Mathlib
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_ff.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuousStatement
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_CompanionTheory_PresSobA_MolBounded_mol_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V], Unimod → ∀ φ : Mat n → ℝ, IsTest φ → ∀ z ∈ GLs n, ∃ L : Lp V 2 μ →L[ℝ] V, ∀ x : Lp V 2 μ, L x = Mol μ φ (⇑x) z := by
  first | exact @GlobalTheory.CompanionTheory.PresSobA.MolBounded.mol_bounded | exact GlobalTheory.CompanionTheory.PresSobA.MolBounded.mol_bounded | (intros; apply GlobalTheory.CompanionTheory.PresSobA.MolBounded.mol_bounded <;> assumption)
end _root_.GlobalTheory.T
