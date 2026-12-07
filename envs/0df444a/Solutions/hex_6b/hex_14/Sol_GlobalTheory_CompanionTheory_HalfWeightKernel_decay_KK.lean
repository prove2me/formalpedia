-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.decay_KK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:54.895767+00:00
-- url     : https://prove2.me/submissions/99bda505-6614-4705-99bd-bdf012645158

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_norm_KK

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
theorem _root_.solution {α β : ℂ} (h : α.im = β.im) (hσ : 1 < (α + β).re) {y : ℝ} (hy : 0 < y) :
    KK α β y =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(α + β).re) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx0 : x ≠ 0 := hx
  have hpos : 0 < x ^ 2 := by positivity
  have e : |x| ^ (-(α + β).re) = (x ^ 2) ^ (-(α + β).re / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [one_mul, Real.norm_of_nonneg (by positivity), norm_KK h hy, e]
  exact Real.rpow_le_rpow_of_nonpos hpos (by nlinarith [sq_nonneg y]) (by linarith)
end GlobalTheory.CompanionTheory.HalfWeightKernel
