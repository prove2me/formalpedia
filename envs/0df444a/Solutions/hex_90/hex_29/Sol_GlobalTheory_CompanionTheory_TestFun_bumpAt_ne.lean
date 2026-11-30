-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TestFun.bumpAt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:42.69786+00:00
-- url     : https://prove2.me/submissions/e4d38a6c-d57a-4b52-967e-07644f7af05e

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_be.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpProfileEqZeroOfLtHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestFun
namespace GlobalTheory.CompanionTheory.TestFun
theorem _root_.solution (δ : ℝ) (hδ : 0 < δ) {s : ℝ} (h : bumpAt δ hδ s ≠ 0) : 1 - δ < s := by
  by_contra hc
  refine h ((bumpAt δ hδ).zero_of_le_dist ?_)
  show δ ≤ dist s 1
  rw [Real.dist_eq, abs_sub_comm]
  exact le_trans (by linarith [not_lt.mp hc]) (le_abs_self _)
end GlobalTheory.CompanionTheory.TestFun
