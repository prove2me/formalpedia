-- Prove2me | solution 1 for GlobalTheory.T.elementary_factor_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:12.199596+00:00
-- url     : https://prove2.me/submissions/d69ce19b-d801-4e17-8bd2-4d3b697130f9

import Mathlib
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_2c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutationStatement
import Theorems.hex_74.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_MoveTransvection_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (N j : ℕ) (ca cb : Fin N) (U : Matrix (Fin N) (Fin N) L) (X' s : L), (cb : ℕ) = ca + 1 → ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j) → IsBlockDiag j U → U.BlockTriangular id → (∀ c, U c c ≠ 0) → U ca ca + s * U ca cb ≠ 0 → X' * (U ca ca + s * U ca cb) = s * U cb cb → ∃ V : Matrix (Fin N) (Fin N) L, IsBlockDiag j V ∧ V.BlockTriangular id ∧ (∀ c, c ≠ cb → V c c ≠ 0) ∧ (1 + Matrix.single cb ca X') * V = U * (1 + Matrix.single cb ca s) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.MoveTransvection.exists_conj | exact GlobalTheory.CompanionTheory.Ar.PB.MoveTransvection.exists_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.MoveTransvection.exists_conj <;> assumption)
end _root_.GlobalTheory.T
