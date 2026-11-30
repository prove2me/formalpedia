-- Prove2me | solution 1 for GlobalTheory.CoordDivision.seg_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:41:56.0793+00:00
-- url     : https://prove2.me/submissions/4b7485f1-51c5-46a3-ac6a-af457c611ecb

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
import Theorems.hex_59.hex_45.Thm_GlobalTheory_CoordDivision_seg_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision
namespace GlobalTheory.CoordDivision
theorem _root_.solution {e : ℕ} {k : Fin e} {z0 z : Fin e → ℂ} {r : ℝ} (hr : 0 < r) (hz0 : z0 k = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ ball z0 r) : seg k t z ∈ ball z0 r := by
  rw [mem_ball, dist_pi_lt_iff hr] at hz ⊢
  intro i
  rw [seg_apply]
  split_ifs with hi
  · subst hi
    have h1 := hz i
    rw [hz0, dist_zero_right] at h1 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z i‖ ≤ 1 * ‖z i‖ := by gcongr; exact ht.2
      _ < r := by simpa using h1
  · exact hz i
end GlobalTheory.CoordDivision
