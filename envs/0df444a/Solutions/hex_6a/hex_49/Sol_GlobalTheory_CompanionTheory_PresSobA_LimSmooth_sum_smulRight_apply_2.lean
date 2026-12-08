-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PresSobA.LimSmooth.sum_smulRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:52:27.433478+00:00
-- url     : https://prove2.me/submissions/50b00456-2195-43fe-ac50-49bf4e74501d

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansionStatement
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
import Definitions.hex_f4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivatives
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.LimSmooth
theorem solution {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} [Fintype ι] (B : ι → CLof (Mat n) ℝ) (c : ι → V) (v : Mat n) :
    (∑ q, (B q).smulRight (c q) : CLof (Mat n) V) v = ∑ q, B q v • c q := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold CLof; try unfold Mat; first | rfl | simp_all | ring | omega | grind | aesop)
