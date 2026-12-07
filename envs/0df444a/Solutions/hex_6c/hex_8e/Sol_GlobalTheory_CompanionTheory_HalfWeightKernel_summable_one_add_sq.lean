-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.summable_one_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:46.848335+00:00
-- url     : https://prove2.me/submissions/f23c7cfb-2aba-45b3-806f-271befd92a42

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel
namespace GlobalTheory.CompanionTheory.HalfWeightKernel
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) :
    Summable fun j : ℤ => (1 + (j : ℝ) ^ 2) ^ (-σ / 2) := by
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow hσ) ?_
  filter_upwards [eventually_cofinite_ne 0] with j hj
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.2 hj
  have hpos : 0 < (j : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have : |(j : ℝ)| ^ (-σ) = ((j : ℝ) ^ 2) ^ (-σ / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [this]
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
end GlobalTheory.CompanionTheory.HalfWeightKernel
