-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TestFun.sqSum_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:42:52.388444+00:00
-- url     : https://prove2.me/submissions/0c4e9463-aa84-4a25-8578-5e6c501aa57a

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
theorem _root_.solution {ι : Type} [Fintype ι] : ContDiff ℝ (⊤ : ℕ∞) (sqSum (ι := ι)) := by
  unfold sqSum
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
end GlobalTheory.CompanionTheory.TestFun
