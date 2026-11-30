-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TestFun.smallF_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:15:03.821182+00:00
-- url     : https://prove2.me/submissions/051be688-283f-4a5a-9094-e736b13d5ea0

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_be.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpProfileEqZeroOfLtHalf
import Theorems.hex_b4.hex_44.Thm_GlobalTheory_CompanionTheory_TestFun_contDiff_mul_of_vanish
import Theorems.hex_45.hex_49.Thm_GlobalTheory_CompanionTheory_TestFun_bumpProfile_eq_zero_of_lt_half
import Theorems.hex_3d.hex_17.Thm_GlobalTheory_CompanionTheory_TestFun_bumpProfile_contDiff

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
theorem _root_.solution (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (smallF m) := by
  refine contDiff_mul_of_vanish (N := fun t : ℝ => t ^ 2) (contDiff_id.pow 2) bumpProfile_contDiff
    bumpProfile_eq_zero_of_lt_half (H := fun t => (t / Real.sqrt (t ^ 2)) ^ m) ?_
  intro y hy
  have hN : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ 2) y := (contDiff_id.pow 2).contDiffAt
  exact (contDiffAt_id.div (hN.sqrt hy.ne') (Real.sqrt_pos.2 hy).ne').pow m
end GlobalTheory.CompanionTheory.TestFun
