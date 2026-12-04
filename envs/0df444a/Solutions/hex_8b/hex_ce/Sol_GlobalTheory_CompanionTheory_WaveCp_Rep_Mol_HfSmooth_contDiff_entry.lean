-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth.contDiff_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:46:04.975571+00:00
-- url     : https://prove2.me/submissions/b99163f4-9c88-42db-92ab-4461806524d1

import Mathlib
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth
namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth
theorem _root_.solution {n : ℕ} (i j : Fin n) : ContDiff ℝ ∞ (fun y : Mat n => y i j) :=
  contDiff_apply_apply ℝ ℂ i j
end GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth
