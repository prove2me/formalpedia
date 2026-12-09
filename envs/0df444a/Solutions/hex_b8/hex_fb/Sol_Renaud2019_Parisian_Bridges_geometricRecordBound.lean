-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.geometricRecordBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:51.674943+00:00
-- url     : https://prove2.me/submissions/9e8c218d-d4f5-4a06-b458-85e2d901dbdc

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter Set
open scoped ENNReal Topology

theorem solution (φ : ℝ) (hφ : 0 < φ) (v : ℝ≥0∞)
    (h : ∀ s > 0, v ≤ ∑' k : ℕ, ENNReal.ofReal (s*Real.exp (-φ*((k : ℝ)*s)))) :
    v ≤ ENNReal.ofReal (1/φ) := by
  let f (s : ℝ) := 1-Real.exp (-φ*s)
  have hder : HasDerivAt f φ 0 := by
    have H := (((hasDerivAt_id (0 : ℝ)).const_mul (-φ)).exp.const_sub 1)
    simpa [f, mul_comm] using H
  have hs : Tendsto (fun s : ℝ => s⁻¹*(1-Real.exp (-φ*s))) (𝓝[>] 0) (𝓝 φ) := by
    simpa [f] using hder.tendsto_slope_zero_right
  have hs' : Tendsto (fun s : ℝ => ENNReal.ofReal ((s⁻¹*(1-Real.exp (-φ*s)))⁻¹))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1/φ))) := by
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hs.inv₀ hφ.ne')
    simpa only [one_div, Function.comp_def] using hlim
  apply ge_of_tendsto hs'
  filter_upwards [self_mem_nhdsWithin] with s hsp
  change 0 < s at hsp
  let r := Real.exp (-φ*s)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hφ) hsp)
  have hr (k : ℕ) : Real.exp (-φ*((k : ℝ)*s)) = r^k := by
    have he : -φ*((k : ℝ)*s) = (k : ℝ)*(-φ*s) := by ring
    rw [he, Real.exp_nat_mul]
  have hv := h s hsp
  simp_rw [hr] at hv
  have hsum : Summable (fun k : ℕ => s * r^k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hsp.le (pow_nonneg hr0 k)) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hv
  exact hv.trans_eq (by simp [mul_comm s, r])
