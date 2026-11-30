-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:23.358803+00:00
-- url     : https://prove2.me/submissions/b3840da8-66ff-4124-a270-aecac36556e8

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (m : ℕ) (hm : 2 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) ≤
      (Real.log (m : ℝ) + 1) / ((m : ℝ) - 1) -
        (Real.log ((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) - 1) := by
  have hx2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have e1 : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  have e2 : (m:ℝ) + 1 - 1 = m := by ring
  rw [e1, e2]
  have hx0 : (0:ℝ) < m := by linarith
  have hl : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by linarith)
  have hLl : Real.log (m:ℝ) ≤ Real.log ((m:ℝ) + 1) := by
    first
    | exact Real.log_le_log hx0 (by linarith)
    | exact Real.log_le_log_of_le hx0 (by linarith)
  have hk : (m:ℝ) * (Real.log ((m:ℝ) + 1) - Real.log m) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((m:ℝ) + 1) / m from div_pos (by linarith) hx0)
    rw [Real.log_div (by positivity) hx0.ne'] at h
    have e : (m:ℝ) * (((m:ℝ) + 1) / m - 1) = 1 := by
      first
      | (field_simp; ring)
      | field_simp
    calc (m:ℝ) * (Real.log ((m:ℝ) + 1) - Real.log m) ≤ (m:ℝ) * (((m:ℝ) + 1) / m - 1) :=
          mul_le_mul_of_nonneg_left h hx0.le
      _ = 1 := e
  have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
  have hA : (m:ℝ) - 1 ≠ 0 := hm1.ne'
  have hB : (m:ℝ) ≠ 0 := hx0.ne'
  have hC : (m:ℝ) + 1 ≠ 0 := by positivity
  have hden : (0:ℝ) < ((m:ℝ) - 1) * m * ((m:ℝ) + 1) := mul_pos (mul_pos hm1 hx0) (by linarith)
  have e : (Real.log (m:ℝ) + 1) / ((m:ℝ) - 1) - (Real.log ((m:ℝ) + 1) + 1) / m
      - Real.log ((m:ℝ) + 1) / (((m:ℝ) + 1) * m)
      = ((Real.log (m:ℝ) + 1) * m * ((m:ℝ) + 1) - (Real.log ((m:ℝ) + 1) + 1) * ((m:ℝ) - 1) * ((m:ℝ) + 1)
          - Real.log ((m:ℝ) + 1) * ((m:ℝ) - 1)) / (((m:ℝ) - 1) * m * ((m:ℝ) + 1)) := by
    first
    | (field_simp; ring)
    | (rw [eq_div_iff hden.ne']; field_simp)
    | (rw [eq_div_iff hden.ne']; field_simp; ring)
  have hnum : 0 ≤ (Real.log (m:ℝ) + 1) * m * ((m:ℝ) + 1)
      - (Real.log ((m:ℝ) + 1) + 1) * ((m:ℝ) - 1) * ((m:ℝ) + 1)
      - Real.log ((m:ℝ) + 1) * ((m:ℝ) - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ (m:ℝ) + 1 by linarith)]
  have := div_nonneg hnum hden.le
  linarith
end ReciprocityTheory.ChartRestriction.G.H1
