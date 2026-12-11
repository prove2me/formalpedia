-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_12_3_9_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T03:02:39.277958+00:00
-- url     : https://prove2.me/submissions/6a93ddfb-ebc1-47d0-8514-a99bbbdfd4ec

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

open MeasureTheory

section Entry1239aHelpers

/-! ### Step 1: Partial fraction expansion of `1 / (exp (2 y) - 1)` for `y > 0` -/

private lemma dirichlet_cos_sum (u : ℝ) (N : ℕ) :
    2 * Real.sin (u / 2) *
        (1 / 2 + ∑ ℓ ∈ Finset.range N, Real.cos (((ℓ : ℝ) + 1) * u)) =
      Real.sin (((N : ℝ) + 1 / 2) * u) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add]
    ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    push_cast
    have hstep : 2 * Real.sin (u / 2) * Real.cos (((N : ℝ) + 1) * u) =
        Real.sin (((N : ℝ) + 1 + 1 / 2) * u) - Real.sin (((N : ℝ) + 1 / 2) * u) := by
      have ha : ((N : ℝ) + 1 + 1 / 2) * u = ((N : ℝ) + 1) * u + u / 2 := by ring
      have hb : ((N : ℝ) + 1 / 2) * u = ((N : ℝ) + 1) * u - u / 2 := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma integral_cos_pi_nat (ℓ : ℕ) :
    (∫ u in (0 : ℝ)..Real.pi, Real.cos (((ℓ : ℝ) + 1) * u)) = 0 := by
  set m : ℝ := (ℓ : ℝ) + 1
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => Real.sin (m * t) / m) (Real.cos (m * u)) u := by
    intro u _
    have h := (((hasDerivAt_id' u).const_mul m).sin).div_const m
    exact h.congr_deriv (by field_simp [hm_pos.ne'])
  have hint : IntervalIntegrable (fun u : ℝ => Real.cos (m * u)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hsin_pi : Real.sin (m * Real.pi) = 0 := by
    have hm_nat : m = ((ℓ + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_nat, Real.sin_nat_mul_pi]
  simp [hsin_pi]

private lemma integral_cosh_shift {y : ℝ} (hy : 0 < y) :
    (∫ u in (0 : ℝ)..Real.pi, Real.cosh ((y / Real.pi) * (Real.pi - u))) =
      Real.pi * Real.sinh y / y := by
  set c : ℝ := y / Real.pi
  have hc_pos : 0 < c := div_pos hy Real.pi_pos
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => -(Real.sinh (c * (Real.pi - t)) / c))
        (Real.cosh (c * (Real.pi - u))) u := by
    intro u _
    have h_inner : HasDerivAt (fun t : ℝ => c * (Real.pi - t)) (-c) u := by
      have h := ((hasDerivAt_id' u).const_sub Real.pi).const_mul c
      exact h.congr_deriv (by ring)
    have h := ((Real.hasDerivAt_sinh (c * (Real.pi - u))).comp u h_inner).div_const c
    refine h.neg.congr_deriv ?_
    field_simp [hc_pos.ne']
  have hint : IntervalIntegrable
      (fun u : ℝ => Real.cosh (c * (Real.pi - u))) volume 0 Real.pi :=
    (Real.continuous_cosh.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hc_pi : c * (Real.pi - 0) = y := by
    dsimp [c]; field_simp [Real.pi_ne_zero]; ring
  rw [sub_self, mul_zero, Real.sinh_zero, zero_div, neg_zero, zero_sub, neg_neg, hc_pi]
  dsimp [c]
  field_simp [Real.pi_ne_zero, hy.ne']

private lemma integral_cosh_shift_mul_cos {y : ℝ} (hy : 0 < y) (ℓ : ℕ) :
    (∫ u in (0 : ℝ)..Real.pi,
      Real.cosh ((y / Real.pi) * (Real.pi - u)) * Real.cos (((ℓ : ℝ) + 1) * u)) =
      Real.pi * Real.sinh y * (y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2)) := by
  set c : ℝ := y / Real.pi
  set m : ℝ := (ℓ : ℝ) + 1
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hden_pos : 0 < c ^ 2 + m ^ 2 := by positivity
  let A : ℝ → ℝ := fun u =>
    (-c * Real.sinh (c * (Real.pi - u)) * Real.cos (m * u) +
      m * Real.cosh (c * (Real.pi - u)) * Real.sin (m * u)) / (c ^ 2 + m ^ 2)
  have hdA : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt A (Real.cosh (c * (Real.pi - u)) * Real.cos (m * u)) u := by
    intro u _
    have h_lin : HasDerivAt (fun t : ℝ => c * (Real.pi - t)) (-c) u := by
      have h := ((hasDerivAt_id' u).const_sub Real.pi).const_mul c
      exact h.congr_deriv (by ring)
    have h_sh : HasDerivAt (fun t : ℝ => Real.sinh (c * (Real.pi - t)))
        (-c * Real.cosh (c * (Real.pi - u))) u := by
      have h := (Real.hasDerivAt_sinh (c * (Real.pi - u))).comp u h_lin
      exact h.congr_deriv (by ring)
    have h_ch : HasDerivAt (fun t : ℝ => Real.cosh (c * (Real.pi - t)))
        (-c * Real.sinh (c * (Real.pi - u))) u := by
      have h := (Real.hasDerivAt_cosh (c * (Real.pi - u))).comp u h_lin
      exact h.congr_deriv (by ring)
    have h_cs : HasDerivAt (fun t : ℝ => Real.cos (m * t)) (-(m * Real.sin (m * u))) u := by
      have h := (Real.hasDerivAt_cos (m * u)).comp u ((hasDerivAt_id' u).const_mul m)
      exact h.congr_deriv (by ring)
    have h_sn : HasDerivAt (fun t : ℝ => Real.sin (m * t)) (m * Real.cos (m * u)) u := by
      have h := (Real.hasDerivAt_sin (m * u)).comp u ((hasDerivAt_id' u).const_mul m)
      exact h.congr_deriv (by ring)
    have hprod := (((h_sh.const_mul (-c)).mul h_cs).add ((h_ch.const_mul m).mul h_sn)).div_const
      (c ^ 2 + m ^ 2)
    refine hprod.congr_deriv ?_
    field_simp [hden_pos.ne']
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ => Real.cosh (c * (Real.pi - u)) * Real.cos (m * u)) volume 0 Real.pi :=
    ((Real.continuous_cosh.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdA hint]
  dsimp [A]
  have hsin_pi : Real.sin (m * Real.pi) = 0 := by
    have hm_nat : m = ((ℓ + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_nat, Real.sin_nat_mul_pi]
  have hc_pi : c * (Real.pi - 0) = y := by
    dsimp [c]; field_simp [Real.pi_ne_zero]; ring
  simp only [sub_self, mul_zero, Real.sinh_zero, hsin_pi, zero_mul, add_zero, zero_div,
    hc_pi, Real.cos_zero, Real.sin_zero, mul_one, zero_sub]
  dsimp [c, m]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd2_ne : y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have hd1_ne : (y / Real.pi) ^ 2 + ((ℓ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hpi_ne, hd1_ne, hd2_ne]

private noncomputable def phiShift (y u : ℝ) : ℝ :=
  if u = 0 then -(y / Real.pi) * Real.sinh y
  else (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) / (2 * Real.sin (u / 2))

private lemma continuousOn_phiShift (y : ℝ) :
    ContinuousOn (phiShift y) (Set.Icc 0 Real.pi) := by
  set c : ℝ := y / Real.pi
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_iff_punctured_nhds]
    have hc_pi : c * (Real.pi - 0) = y := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    have hd_num : HasDerivAt (fun t : ℝ => Real.cosh (c * (Real.pi - t)))
        (-c * Real.sinh y) 0 := by
      have h_lin : HasDerivAt (fun t : ℝ => c * (Real.pi - t)) (-c) 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).const_sub Real.pi).const_mul c
        exact h.congr_deriv (by ring)
      have h := (Real.hasDerivAt_cosh (c * (Real.pi - 0))).comp (0 : ℝ) h_lin
      rw [hc_pi] at h
      exact h.congr_deriv (by ring)
    have hsl_num : Filter.Tendsto
        (fun t : ℝ => (Real.cosh (c * (Real.pi - t)) - Real.cosh y) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds (-c * Real.sinh y)) := by
      have h := hd_num.tendsto_slope_zero
      rw [hc_pi] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [smul_eq_mul, inv_mul_eq_div]
    have hd_den : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) 1 0 := by
      have h_half : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
      have h := ((Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ) h_half).const_mul 2
      exact h.congr_deriv (by simp)
    have hsl_den : Filter.Tendsto
        (fun t : ℝ => (2 * Real.sin (t / 2)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have h := hd_den.tendsto_slope_zero
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [smul_eq_mul, inv_mul_eq_div]
    have hquot := Filter.Tendsto.div hsl_num hsl_den one_ne_zero
    have hval : (-c * Real.sinh y) / 1 = phiShift y 0 := by
      simp [phiShift, c]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    dsimp [Function.comp, phiShift, c]
    rw [if_neg ht_ne]
    by_cases hs : Real.sin (t / 2) = 0
    · simp [hs]
    · have h2s : 2 * Real.sin (t / 2) ≠ 0 := mul_ne_zero two_ne_zero hs
      field_simp [ht_ne, h2s]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hsin_pos : 0 < Real.sin (u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hu.2, Real.pi_pos])
    have hc_at : ContinuousAt
        (fun t : ℝ => (Real.cosh (c * (Real.pi - t)) - Real.cosh y) / (2 * Real.sin (t / 2))) u :=
      ((Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).sub
        continuous_const).continuousAt.div
        (continuous_const.mul
          (Real.continuous_sin.comp (continuous_id.div_const 2))).continuousAt
        (by positivity)
    have hc' : ContinuousAt (phiShift y) u := by
      refine hc_at.congr ?_
      filter_upwards [eventually_ne_nhds hu0] with t ht
      simp [phiShift, c, ht]
    exact hc'.continuousWithinAt

private lemma riemann_lebesgue_phiShift (y : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => ∫ u in (0 : ℝ)..Real.pi,
        phiShift y u * Real.sin (((N : ℝ) + 1 / 2) * u))
      Filter.atTop (nhds 0) := by
  set c : ℝ := y / Real.pi
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcont := continuousOn_phiShift y
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hpi_pos.le⟩)
  set M1 : ℝ := M + 1
  have hM1_pos : 0 < M1 := by dsimp [M1]; linarith
  set δ : ℝ := min (Real.pi / 2) (ε / (4 * M1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_eps : M1 * δ ≤ ε / 4 := by
    have h : δ ≤ ε / (4 * M1) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h hM1_pos.le
    have h3 : M1 * (ε / (4 * M1)) = ε / 4 := by field_simp [hM1_pos.ne']
    linarith
  let phi' : ℝ → ℝ := fun u =>
    ((-c * Real.sinh (c * (Real.pi - u))) * (2 * Real.sin (u / 2)) -
      (Real.cosh (c * (Real.pi - u)) - Real.cosh y) * Real.cos (u / 2)) /
      (2 * Real.sin (u / 2)) ^ 2
  have hphi'_cont : ContinuousOn phi' (Set.Icc δ Real.pi) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    have hsin_pos : 0 < Real.sin (u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hu.2])
    have hnum_c : Continuous (fun t : ℝ =>
        (-c * Real.sinh (c * (Real.pi - t))) * (2 * Real.sin (t / 2)) -
          (Real.cosh (c * (Real.pi - t)) - Real.cosh y) * Real.cos (t / 2)) :=
      ((continuous_const.mul (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul
        (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)))).sub
        (((Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).sub continuous_const).mul
          (Real.continuous_cos.comp (continuous_id.div_const 2)))
    have hden_c : Continuous (fun t : ℝ => (2 * Real.sin (t / 2)) ^ 2) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).pow 2
    exact (hnum_c.continuousAt.div hden_c.continuousAt (by positivity)).continuousWithinAt
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi'_cont
  have hM'_nn : 0 ≤ M' := le_trans (norm_nonneg _) (hM' δ ⟨le_rfl, hδ_lt.le⟩)
  have hd_phi : ∀ u ∈ Set.Icc δ Real.pi, HasDerivAt (phiShift y) (phi' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
    have hsin_pos : 0 < Real.sin (u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hu.2])
    have h_lin : HasDerivAt (fun t : ℝ => c * (Real.pi - t)) (-c) u := by
      have h := ((hasDerivAt_id' u).const_sub Real.pi).const_mul c
      exact h.congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t : ℝ => Real.cosh (c * (Real.pi - t)) - Real.cosh y)
        (-c * Real.sinh (c * (Real.pi - u))) u := by
      have h := ((Real.hasDerivAt_cosh (c * (Real.pi - u))).comp u h_lin).sub_const (Real.cosh y)
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) (Real.cos (u / 2)) u := by
      have hh : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id' u).div_const 2
      have h := ((Real.hasDerivAt_sin (u / 2)).comp u hh).const_mul 2
      exact h.congr_deriv (by ring)
    have hdq := hd1.div hd2 (by positivity)
    exact hdq.congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hu_pos.ne'] with t ht
      simp [phiShift, c, ht])
  set C : ℝ := 2 * M1 + M' * (Real.pi - δ)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  set ω : ℝ := (N : ℝ) + 1 / 2
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hf_cont : ContinuousOn
      (fun u : ℝ => phiShift y u * Real.sin (ω * u)) (Set.Icc 0 Real.pi) :=
    hcont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hi1 : IntervalIntegrable
      (fun u : ℝ => phiShift y u * Real.sin (ω * u)) volume 0 δ :=
    (hf_cont.mono (Set.Icc_subset_Icc le_rfl hδ_lt.le)).intervalIntegrable_of_Icc hδ_pos.le
  have hi2 : IntervalIntegrable
      (fun u : ℝ => phiShift y u * Real.sin (ω * u)) volume δ Real.pi :=
    (hf_cont.mono (Set.Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc hδ_lt.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hb1 : |∫ u in (0 : ℝ)..δ, phiShift y u * Real.sin (ω * u)| ≤ ε / 4 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M1)
      (f := fun u : ℝ => phiShift y u * Real.sin (ω * u)) (a := 0) (b := δ) (by
        intro u hu
        rw [Set.uIoc_of_le hδ_pos.le] at hu
        have h1 := hM u ⟨hu.1.le, le_trans hu.2 hδ_lt.le⟩
        have h2 : ‖Real.sin (ω * u)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
        rw [norm_mul]
        calc ‖phiShift y u‖ * ‖Real.sin (ω * u)‖
            ≤ M * 1 := mul_le_mul h1 h2 (norm_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_pos), sub_zero] at hnorm
    linarith
  have hb2 : |∫ u in δ..Real.pi, phiShift y u * Real.sin (ω * u)| < ε / 2 := by
    let B : ℝ → ℝ := fun u => -(phiShift y u * Real.cos (ω * u) / ω)
    have hdB : ∀ u ∈ Set.uIcc δ Real.pi,
        HasDerivAt B (phiShift y u * Real.sin (ω * u) - phi' u * Real.cos (ω * u) / ω) u := by
      intro u hu
      rw [Set.uIcc_of_le hδ_lt.le] at hu
      have hd_c : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-(ω * Real.sin (ω * u))) u := by
        have h := (Real.hasDerivAt_cos (ω * u)).comp u ((hasDerivAt_id' u).const_mul ω)
        exact h.congr_deriv (by ring)
      have hprod := (((hd_phi u hu).mul hd_c).div_const ω).neg
      refine hprod.congr_deriv ?_
      field_simp [hω_pos.ne']
      ring
    have hi_rem : IntervalIntegrable
        (fun u : ℝ => phi' u * Real.cos (ω * u) / ω) volume δ Real.pi :=
      ((hphi'_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).div_const
        ω).intervalIntegrable_of_Icc hδ_lt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdB (hi2.sub hi_rem)
    rw [intervalIntegral.integral_sub hi2 hi_rem] at hftc
    have hibp : (∫ u in δ..Real.pi, phiShift y u * Real.sin (ω * u)) =
        (B Real.pi - B δ) + ∫ u in δ..Real.pi, phi' u * Real.cos (ω * u) / ω := by
      linarith
    rw [hibp]
    have hB_hi : |B Real.pi| ≤ M1 / ω := by
      dsimp [B]
      rw [abs_neg, abs_div, abs_of_pos hω_pos, abs_mul]
      have h1 : |phiShift y Real.pi| ≤ M := by
        simpa [Real.norm_eq_abs] using hM Real.pi ⟨hpi_pos.le, le_rfl⟩
      have hprod : |phiShift y Real.pi| * |Real.cos (ω * Real.pi)| ≤ M1 := by
        calc |phiShift y Real.pi| * |Real.cos (ω * Real.pi)|
            ≤ M * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith
      exact div_le_div_of_nonneg_right hprod hω_pos.le
    have hB_lo : |B δ| ≤ M1 / ω := by
      dsimp [B]
      rw [abs_neg, abs_div, abs_of_pos hω_pos, abs_mul]
      have h1 : |phiShift y δ| ≤ M := by
        simpa [Real.norm_eq_abs] using hM δ ⟨hδ_pos.le, hδ_lt.le⟩
      have hprod : |phiShift y δ| * |Real.cos (ω * δ)| ≤ M1 := by
        calc |phiShift y δ| * |Real.cos (ω * δ)|
            ≤ M * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) hM_nn
          _ ≤ M1 := by dsimp [M1]; linarith
      exact div_le_div_of_nonneg_right hprod hω_pos.le
    have h_int_rem : |∫ u in δ..Real.pi, phi' u * Real.cos (ω * u) / ω| ≤
        (M' / ω) * (Real.pi - δ) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M' / ω)
        (f := fun u : ℝ => phi' u * Real.cos (ω * u) / ω) (a := δ) (b := Real.pi) (by
          intro u hu
          rw [Set.uIoc_of_le hδ_lt.le] at hu
          have h1 := hM' u ⟨hu.1.le, hu.2⟩
          have h2 : ‖Real.cos (ω * u)‖ ≤ 1 := by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
          rw [norm_div, norm_mul, Real.norm_of_nonneg hω_pos.le]
          have hprod : ‖phi' u‖ * ‖Real.cos (ω * u)‖ ≤ M' := by
            calc ‖phi' u‖ * ‖Real.cos (ω * u)‖
                ≤ M' * 1 := mul_le_mul h1 h2 (norm_nonneg _) hM'_nn
              _ = M' := mul_one M'
          exact div_le_div_of_nonneg_right hprod hω_pos.le)
      rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt)] at hn
    have htri1 := abs_add_le (B Real.pi - B δ)
      (∫ u in δ..Real.pi, phi' u * Real.cos (ω * u) / ω)
    have htri2 := abs_sub (B Real.pi) (B δ)
    have htot : |(B Real.pi - B δ) +
        ∫ u in δ..Real.pi, phi' u * Real.cos (ω * u) / ω| ≤ C / ω := by
      have hrew : M1 / ω + M1 / ω + (M' / ω) * (Real.pi - δ) = C / ω := by
        dsimp [C]; ring
      linarith
    have hC_lt : C / ω < ε / 2 := by
      rw [div_lt_iff₀ hω_pos]
      have hhalf_pos : 0 < ε / 2 := by positivity
      have hN0_lt : C / (ε / 2) < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
      have h1 : C < (N : ℝ) * (ε / 2) := (div_lt_iff₀ hhalf_pos).mp hN0_lt
      dsimp [ω]
      linarith
    linarith
  have htri := abs_add_le
    (∫ u in (0 : ℝ)..δ, phiShift y u * Real.sin (ω * u))
    (∫ u in δ..Real.pi, phiShift y u * Real.sin (ω * u))
  linarith

private lemma coth_partial_fraction_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun ℓ : ℕ => y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2))
      (1 / (Real.exp (2 * y) - 1) + 1 / 2 - 1 / (2 * y)) := by
  have hsum : Summable (fun ℓ : ℕ => y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2)) := by
    have hp2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hp2_shift : Summable (fun ℓ : ℕ => (y / Real.pi ^ 2) * (((ℓ + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr hp2).mul_left (y / Real.pi ^ 2)
    refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) hp2_shift
    push_cast
    have hden_ge : Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2 ≤
        y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by nlinarith
    have hden_pos : 0 < Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by positivity
    calc y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2)
        ≤ y / (Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_left hy.le hden_pos hden_ge
      _ = y / Real.pi ^ 2 * (((ℓ : ℝ) + 1) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [hsum.hasSum_iff_tendsto_nat]
  have h_sinh_pos : 0 < Real.sinh y := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp y := by rwa [Real.one_lt_exp_iff]
    have h2 : Real.exp (-y) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have h_id : ∀ N : ℕ,
      Real.pi * Real.sinh y / (2 * y) +
        Real.pi * Real.sinh y *
          (∑ ℓ ∈ Finset.range N, y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2)) -
        Real.pi * Real.cosh y / 2 =
      ∫ u in (0 : ℝ)..Real.pi, phiShift y u * Real.sin (((N : ℝ) + 1 / 2) * u) := by
    intro N
    have h_pt : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
        (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) *
          (1 / 2 + ∑ ℓ ∈ Finset.range N, Real.cos (((ℓ : ℝ) + 1) * u)) =
        phiShift y u * Real.sin (((N : ℝ) + 1 / 2) * u) := by
      intro u hu
      rw [Set.uIcc_of_le Real.pi_pos.le] at hu
      by_cases hu0 : u = 0
      · subst hu0
        simp [phiShift]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hsin_pos : 0 < Real.sin (u / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hu.2])
        dsimp [phiShift]
        rw [if_neg hu0, ← dirichlet_cos_sum u N]
        field_simp [hsin_pos.ne']
    rw [← intervalIntegral.integral_congr h_pt]
    clear h_pt
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero]
      have hi1 : IntervalIntegrable
          (fun u : ℝ => Real.cosh ((y / Real.pi) * (Real.pi - u)) * (1 / 2))
          volume 0 Real.pi :=
        ((Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).mul
          continuous_const).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun _ : ℝ => Real.cosh y * (1 / 2)) volume 0 Real.pi :=
        continuous_const.intervalIntegrable _ _
      have hfun : (fun u : ℝ => (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) * (1 / 2)) =
          (fun u : ℝ => Real.cosh ((y / Real.pi) * (Real.pi - u)) * (1 / 2) -
            Real.cosh y * (1 / 2)) := by
        ext u; ring
      rw [hfun, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_mul_const, integral_cosh_shift hy,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    | succ m ihm =>
      have hfun : (fun u : ℝ => (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) *
          (1 / 2 + ∑ ℓ ∈ Finset.range (m + 1), Real.cos (((ℓ : ℝ) + 1) * u))) =
        (fun u : ℝ => (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) *
            (1 / 2 + ∑ ℓ ∈ Finset.range m, Real.cos (((ℓ : ℝ) + 1) * u)) +
          (Real.cosh ((y / Real.pi) * (Real.pi - u)) * Real.cos (((m : ℝ) + 1) * u) -
            Real.cosh y * Real.cos (((m : ℝ) + 1) * u))) := by
        ext u; rw [Finset.sum_range_succ]; ring
      have hi_prev : IntervalIntegrable
          (fun u : ℝ => (Real.cosh ((y / Real.pi) * (Real.pi - u)) - Real.cosh y) *
            (1 / 2 + ∑ ℓ ∈ Finset.range m, Real.cos (((ℓ : ℝ) + 1) * u))) volume 0 Real.pi :=
        (((Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).sub continuous_const).mul
          (continuous_const.add
            (continuous_finsetSum (Finset.range m) (fun ℓ _ =>
              Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
      have hi_ch : IntervalIntegrable
          (fun u : ℝ => Real.cosh ((y / Real.pi) * (Real.pi - u)) * Real.cos (((m : ℝ) + 1) * u))
          volume 0 Real.pi :=
        ((Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi_cs : IntervalIntegrable
          (fun u : ℝ => Real.cosh y * Real.cos (((m : ℝ) + 1) * u)) volume 0 Real.pi :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_add hi_prev (hi_ch.sub hi_cs),
        intervalIntegral.integral_sub hi_ch hi_cs,
        ← ihm, integral_cosh_shift_mul_cos hy m,
        intervalIntegral.integral_const_mul, integral_cos_pi_nat m,
        Finset.sum_range_succ]
      ring
  have hrl := riemann_lebesgue_phiShift y
  have hdiv := ((hrl.add (tendsto_const_nhds
      (x := Real.pi * Real.cosh y / 2 - Real.pi * Real.sinh y / (2 * y)))).div_const
      (Real.pi * Real.sinh y))
  have htarget : (0 + (Real.pi * Real.cosh y / 2 - Real.pi * Real.sinh y / (2 * y))) /
      (Real.pi * Real.sinh y) =
      1 / (Real.exp (2 * y) - 1) + 1 / 2 - 1 / (2 * y) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsh_ne : Real.sinh y ≠ 0 := h_sinh_pos.ne'
    have he2_gt1 : 1 < Real.exp (2 * y) := by
      rw [Real.one_lt_exp_iff]; linarith
    have he2_sub_ne : Real.exp (2 * y) - 1 ≠ 0 := (sub_pos.mpr he2_gt1).ne'
    have hquot : Real.cosh y / (2 * Real.sinh y) = 1 / (Real.exp (2 * y) - 1) + 1 / 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hey_pos : 0 < Real.exp y := Real.exp_pos y
      have he_neg : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
      have he_2y : Real.exp (2 * y) = Real.exp y ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [he_neg, he_2y]
      have hdiff_ne : Real.exp y - (Real.exp y)⁻¹ ≠ 0 := by
        have h1 : 1 < Real.exp y := by rwa [Real.one_lt_exp_iff]
        have h2 : (Real.exp y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        linarith
      have hsq_sub : Real.exp y ^ 2 - 1 ≠ 0 := by rwa [← he_2y]
      field_simp [hey_pos.ne', hdiff_ne, hsq_sub]
      ring
    have h1 : (0 + (Real.pi * Real.cosh y / 2 - Real.pi * Real.sinh y / (2 * y))) /
        (Real.pi * Real.sinh y) =
        Real.cosh y / (2 * Real.sinh y) - 1 / (2 * y) := by
      field_simp [hpi_ne, hsh_ne, hy.ne']
      ring
    rw [h1, hquot]
  rw [htarget] at hdiv
  refine hdiv.congr (fun N => ?_)
  have hid := h_id N
  have hnum : (∫ u in (0 : ℝ)..Real.pi, phiShift y u * Real.sin (((N : ℝ) + 1 / 2) * u)) +
      (Real.pi * Real.cosh y / 2 - Real.pi * Real.sinh y / (2 * y)) =
    (Real.pi * Real.sinh y) *
      (∑ ℓ ∈ Finset.range N, y / (y ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2)) := by
    linarith
  have hden_ne : Real.pi * Real.sinh y ≠ 0 := mul_ne_zero Real.pi_ne_zero h_sinh_pos.ne'
  rw [hnum, mul_div_cancel_left₀ _ hden_ne]

/-! ### Step 2: Summability of Lambert series, Zeta values, and double-series identity -/

private lemma summable_lambert_odd {α : ℝ} (hα : 0 < α) (r : ℕ) :
    Summable (fun m : ℕ =>
      1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1))) := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * r + 2))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have hdom : Summable (fun m : ℕ => (1 / (2 * α)) * (((m + 1 : ℕ) : ℝ) ^ (2 * r + 2))⁻¹) :=
    ((summable_nat_add_iff 1).mpr hp).mul_left (1 / (2 * α))
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
  · have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hexp : 1 < Real.exp (2 * ((m : ℝ) + 1) * α) := by
      rw [Real.one_lt_exp_iff]; positivity
    have hsub : 0 < Real.exp (2 * ((m : ℝ) + 1) * α) - 1 := sub_pos.mpr hexp
    positivity
  · push_cast
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hexp_ge : 2 * ((m : ℝ) + 1) * α ≤ Real.exp (2 * ((m : ℝ) + 1) * α) - 1 := by
      have h := Real.add_one_le_exp (2 * ((m : ℝ) + 1) * α)
      linarith
    have hden_ge : 2 * α * ((m : ℝ) + 1) ^ (2 * r + 2) ≤
        ((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1) := by
      calc 2 * α * ((m : ℝ) + 1) ^ (2 * r + 2)
          = ((m : ℝ) + 1) ^ (2 * r + 1) * (2 * ((m : ℝ) + 1) * α) := by
              rw [pow_succ]; ring
        _ ≤ ((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    calc 1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1))
        ≤ 1 / (2 * α * ((m : ℝ) + 1) ^ (2 * r + 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
      _ = 1 / (2 * α) * (((m : ℝ) + 1) ^ (2 * r + 2))⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

private lemma summable_inv_pow_shift {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s) := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_pow_inv.mpr hs
  have hsh := (summable_nat_add_iff 1).mpr hp
  refine hsh.congr (fun m => ?_)
  push_cast
  ring

private lemma tsum_zeta_even_shift {q : ℕ} (hq : 1 ≤ q) :
    (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * q)) =
      (-1 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (2 * q - 1) * Real.pi ^ (2 * q) *
        ((bernoulli (2 * q) : ℚ) : ℝ) / (((2 * q).factorial : ℕ) : ℝ) := by
  have hq_ne : q ≠ 0 := by omega
  have hz := hasSum_zeta_nat hq_ne
  rw [← hasSum_nat_add_iff' 1] at hz
  rw [Finset.sum_range_one] at hz
  have h0 : 1 / ((0 : ℕ) : ℝ) ^ (2 * q) = 0 := by
    have h2q : 2 * q ≠ 0 := by omega
    simp [zero_pow h2q]
  rw [h0, sub_zero] at hz
  have hfun : (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * q)) =
      (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (2 * q)) := by
    ext m; push_cast; rfl
  rw [hfun] at hz
  exact hz.tsum_eq

private lemma riemannZeta_odd_re_eq_tsum {r : ℕ} (hr : 1 ≤ r) :
    (riemannZeta (2 * (r : ℂ) + 1)).re =
      ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 1) := by
  have hs_re : 1 < (2 * (r : ℂ) + 1).re := by
    have hcast : (2 * (r : ℂ) + 1) = (((2 * r + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
    have : (3 : ℕ) ≤ 2 * r + 1 := by omega
    have hr3 : (3 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hterm : ∀ m : ℕ,
      (1 / ((m : ℂ) + 1) ^ (2 * (r : ℂ) + 1)) =
        (((1 / ((m : ℝ) + 1) ^ (2 * r + 1) : ℝ)) : ℂ) := by
    intro m
    have hexp : (2 * (r : ℂ) + 1) = ((2 * r + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.cpow_natCast]
    push_cast
    rfl
  simp_rw [hterm]
  have hsum_C : Summable (fun m : ℕ => (((1 / ((m : ℝ) + 1) ^ (2 * r + 1) : ℝ)) : ℂ)) :=
    Complex.summable_ofReal.mpr (summable_inv_pow_shift (by omega : 1 < 2 * r + 1))
  rw [Complex.re_tsum hsum_C]
  simp only [Complex.ofReal_re]

private noncomputable def kernelU (α β : ℝ) (r m ℓ : ℕ) : ℝ :=
  1 / (((m : ℝ) + 1) ^ (2 * r) * (((m : ℝ) + 1) ^ 2 * α + ((ℓ : ℝ) + 1) ^ 2 * β))

private lemma lambert_side_eq_double_tsum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {r : ℕ} (hr : 1 ≤ r) :
    (∀ m : ℕ, Summable (fun ℓ : ℕ => kernelU α β r m ℓ)) ∧
    Summable (Function.uncurry (kernelU α β r)) ∧
    (riemannZeta (2 * (r : ℂ) + 1)).re / 2 +
        (∑' m : ℕ, 1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1))) =
      (1 / (2 * α)) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)) +
        ∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ := by
  have h_row : ∀ m : ℕ,
      HasSum (fun ℓ : ℕ => kernelU α β r m ℓ)
        (1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1)) +
          (1 / 2) * (1 / ((m : ℝ) + 1) ^ (2 * r + 1)) -
          (1 / (2 * α)) * (1 / ((m : ℝ) + 1) ^ (2 * r + 2))) := by
    intro m
    set n : ℝ := (m : ℝ) + 1
    have hn_pos : 0 < n := by dsimp [n]; positivity
    have hy_pos : 0 < n * α := mul_pos hn_pos hα
    have hpf := (coth_partial_fraction_hasSum hy_pos).mul_left (1 / n ^ (2 * r + 1))
    have hfun : (fun ℓ : ℕ =>
        (1 / n ^ (2 * r + 1)) * ((n * α) / ((n * α) ^ 2 + Real.pi ^ 2 * ((ℓ : ℝ) + 1) ^ 2))) =
        (fun ℓ : ℕ => kernelU α β r m ℓ) := by
      ext ℓ
      dsimp [kernelU, n]
      rw [← hαβ]
      have hden1 : ((m : ℝ) + 1) ^ 2 * α + ((ℓ : ℝ) + 1) ^ 2 * β ≠ 0 := by positivity
      have hden2 : (((m : ℝ) + 1) * α) ^ 2 + α * β * ((ℓ : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hn_pos.ne', hα.ne', hden1, hden2]
      ring
    have hval : (1 / n ^ (2 * r + 1)) *
        (1 / (Real.exp (2 * (n * α)) - 1) + 1 / 2 - 1 / (2 * (n * α))) =
        1 / (n ^ (2 * r + 1) * (Real.exp (2 * n * α) - 1)) +
          (1 / 2) * (1 / n ^ (2 * r + 1)) -
          (1 / (2 * α)) * (1 / n ^ (2 * r + 2)) := by
      have hexp_gt1 : 1 < Real.exp (2 * n * α) := by
        rw [Real.one_lt_exp_iff]; positivity
      have hexp_ne : Real.exp (2 * n * α) - 1 ≠ 0 := (sub_pos.mpr hexp_gt1).ne'
      rw [show 2 * (n * α) = 2 * n * α by ring, pow_succ n (2 * r + 1)]
      field_simp [hn_pos.ne', hα.ne', hexp_ne]
    rwa [hfun, hval] at hpf
  have h_row_sum : ∀ m : ℕ, Summable (fun ℓ : ℕ => kernelU α β r m ℓ) :=
    fun m => (h_row m).summable
  have h_lam_sum := summable_lambert_odd hα r
  have h_z1_sum := (summable_inv_pow_shift (by omega : 1 < 2 * r + 1)).mul_left (1 / 2 : ℝ)
  have h_z2_sum := (summable_inv_pow_shift (by omega : 1 < 2 * r + 2)).mul_left (1 / (2 * α))
  have h_outer_sum : Summable (fun m : ℕ => ∑' ℓ : ℕ, kernelU α β r m ℓ) := by
    have h3 := (h_lam_sum.add h_z1_sum).sub h_z2_sum
    exact h3.congr (fun m => ((h_row m).tsum_eq).symm)
  have h_nn : 0 ≤ Function.uncurry (kernelU α β r) := by
    intro p
    dsimp [Function.uncurry, kernelU]
    positivity
  have h_prod_sum : Summable (Function.uncurry (kernelU α β r)) :=
    (summable_prod_of_nonneg h_nn).mpr ⟨h_row_sum, h_outer_sum⟩
  refine ⟨h_row_sum, h_prod_sum, ?_⟩
  have h_tsum_eq : (∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ) =
      (∑' m : ℕ, 1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1))) +
        (1 / 2) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 1)) -
        (1 / (2 * α)) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)) := by
    have hcongr : (∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ) =
        ∑' m : ℕ, (1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1)) +
          (1 / 2) * (1 / ((m : ℝ) + 1) ^ (2 * r + 1)) -
          (1 / (2 * α)) * (1 / ((m : ℝ) + 1) ^ (2 * r + 2))) :=
      tsum_congr (fun m => (h_row m).tsum_eq)
    rw [hcongr, Summable.tsum_sub (h_lam_sum.add h_z1_sum) h_z2_sum,
      Summable.tsum_add h_lam_sum h_z1_sum, tsum_mul_left, tsum_mul_left]
  rw [riemannZeta_odd_re_eq_tsum hr]
  linarith

/-! ### Step 3: Polynomial factorization and Bernoulli identity -/

private lemma pow_sub_neg_pow_factor (A B : ℝ) (r : ℕ) :
    A ^ r - (-B) ^ r =
      (A + B) * ∑ j ∈ Finset.range r, A ^ (r - 1 - j) * (-B) ^ j := by
  induction r with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, mul_add]
    have hpull : (∑ j ∈ Finset.range m, A ^ (m + 1 - 1 - j) * (-B) ^ j) =
        A * ∑ j ∈ Finset.range m, A ^ (m - 1 - j) * (-B) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ]
      ring
    have h_shift : (A + B) * (∑ j ∈ Finset.range m, A ^ (m + 1 - 1 - j) * (-B) ^ j) =
        A * ((A + B) * ∑ j ∈ Finset.range m, A ^ (m - 1 - j) * (-B) ^ j) := by
      rw [hpull]; ring
    have h_last : m + 1 - 1 - m = 0 := by omega
    rw [h_shift, ← ihm, h_last, pow_zero, one_mul, pow_succ A m, pow_succ (-B) m]
    ring

end Entry1239aHelpers

theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = Real.pi ^ 2)
    (r : ℕ) (hr : 1 ≤ r) :
    Summable (fun m : ℕ =>
      1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1))) ∧
    Summable (fun m : ℕ =>
      1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * β) - 1))) ∧
    ((4 * α) ^ r)⁻¹ * ((riemannZeta (2 * (r : ℂ) + 1)).re / 2
          + ∑' m : ℕ,
              1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * α) - 1)))
        - ((-(4 * β)) ^ r)⁻¹ * ((riemannZeta (2 * (r : ℂ) + 1)).re / 2
          + ∑' m : ℕ,
              1 / (((m : ℝ) + 1) ^ (2 * r + 1) * (Real.exp (2 * ((m : ℝ) + 1) * β) - 1)))
      = -∑ k ∈ Finset.range (r + 2),
          (-1 : ℝ) ^ k * ((bernoulli (2 * k) : ℚ) : ℝ)
            * ((bernoulli (2 * (r + 1 - k)) : ℚ) : ℝ)
            * α ^ (r + 1 - k) * β ^ k
            / (((Nat.factorial (2 * k) : ℕ) : ℝ)
                * ((Nat.factorial (2 * (r + 1 - k)) : ℕ) : ℝ)) := by
  have hsum_α := summable_lambert_odd hα r
  have hsum_β := summable_lambert_odd hβ r
  refine ⟨hsum_α, hsum_β, ?_⟩
  have hβα : β * α = Real.pi ^ 2 := by linarith
  obtain ⟨hrow_α, hprod_α, hEq_α⟩ := lambert_side_eq_double_tsum hα hβ hαβ hr
  obtain ⟨hrow_β, hprod_β, hEq_β⟩ := lambert_side_eq_double_tsum hβ hα hβα hr
  -- Swap summation order in ∑' ℓ, ∑' m, kernelU β α r ℓ m = ∑' m, ∑' ℓ, kernelU β α r ℓ m
  have hcol_β : ∀ m : ℕ, Summable (fun ℓ : ℕ => kernelU β α r ℓ m) := by
    have hswap_sum : Summable ((Function.uncurry (kernelU β α r)) ∘ Prod.swap) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_β
    have hnn : 0 ≤ (Function.uncurry (kernelU β α r)) ∘ Prod.swap := by
      intro p; dsimp [Function.uncurry, kernelU]; positivity
    exact ((summable_prod_of_nonneg hnn).mp hswap_sum).1
  have houter_α : Summable (fun m : ℕ => ∑' ℓ : ℕ, kernelU α β r m ℓ) := by
    have hnn : 0 ≤ Function.uncurry (kernelU α β r) := by
      intro p; dsimp [Function.uncurry, kernelU]; positivity
    exact ((summable_prod_of_nonneg hnn).mp hprod_α).2
  have houter_β_swapped : Summable (fun m : ℕ => ∑' ℓ : ℕ, kernelU β α r ℓ m) := by
    have hswap_sum : Summable ((Function.uncurry (kernelU β α r)) ∘ Prod.swap) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_β
    have hnn : 0 ≤ (Function.uncurry (kernelU β α r)) ∘ Prod.swap := by
      intro p; dsimp [Function.uncurry, kernelU]; positivity
    exact ((summable_prod_of_nonneg hnn).mp hswap_sum).2
  have hcomm_β : (∑' ℓ : ℕ, ∑' m : ℕ, kernelU β α r ℓ m) =
      ∑' m : ℕ, ∑' ℓ : ℕ, kernelU β α r ℓ m :=
    (hprod_β.tsum_comm' hrow_β hcol_β).symm
  rw [hEq_α, hEq_β, hcomm_β]
  -- Pointwise partial-fraction cancellation on (m, ℓ)
  have h_pt_diff : ∀ (m ℓ : ℕ),
      ((4 * α) ^ r)⁻¹ * kernelU α β r m ℓ - ((-(4 * β)) ^ r)⁻¹ * kernelU β α r ℓ m =
        ∑ j ∈ Finset.range r,
          ((4 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ j / (α ^ (r - j) * β ^ (j + 1)) *
            (1 / ((m : ℝ) + 1) ^ (2 * (r - j))) *
            (1 / ((ℓ : ℝ) + 1) ^ (2 * (j + 1))) := by
    intro m ℓ
    set n : ℝ := (m : ℝ) + 1
    set L : ℝ := (ℓ : ℝ) + 1
    have hn_pos : 0 < n := by dsimp [n]; positivity
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hden_pos : 0 < n ^ 2 * α + L ^ 2 * β := by positivity
    have hfac := pow_sub_neg_pow_factor (L ^ 2 * β) (n ^ 2 * α) r
    dsimp [kernelU]
    change ((4 * α) ^ r)⁻¹ * (1 / (n ^ (2 * r) * (n ^ 2 * α + L ^ 2 * β))) -
        ((-(4 * β)) ^ r)⁻¹ * (1 / (L ^ (2 * r) * (L ^ 2 * β + n ^ 2 * α))) =
      ∑ j ∈ Finset.range r,
        ((4 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ j / (α ^ (r - j) * β ^ (j + 1)) *
          (1 / n ^ (2 * (r - j))) * (1 / L ^ (2 * (j + 1)))
    have h4α : (4 * α) ^ r = (4 : ℝ) ^ r * α ^ r := mul_pow 4 α r
    have h4β : (-(4 * β)) ^ r = (-1 : ℝ) ^ r * (4 : ℝ) ^ r * β ^ r := by
      calc (-(4 * β)) ^ r = ((-1 : ℝ) * (4 * β)) ^ r := by ring_nf
        _ = (-1 : ℝ) ^ r * (4 * β) ^ r := mul_pow (-1) (4 * β) r
        _ = (-1 : ℝ) ^ r * (4 : ℝ) ^ r * β ^ r := by rw [mul_pow 4 β r]; ring
    have hm1_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have h4_ne : (4 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hαr_ne : α ^ r ≠ 0 := pow_ne_zero r hα.ne'
    have hβr_ne : β ^ r ≠ 0 := pow_ne_zero r hβ.ne'
    have hn2r_ne : n ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) hn_pos.ne'
    have hL2r_ne : L ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) hL_pos.ne'
    have hlhs_combine :
        ((4 * α) ^ r)⁻¹ * (1 / (n ^ (2 * r) * (n ^ 2 * α + L ^ 2 * β))) -
          ((-(4 * β)) ^ r)⁻¹ * (1 / (L ^ (2 * r) * (L ^ 2 * β + n ^ 2 * α))) =
        ((L ^ 2 * β) ^ r - (-(n ^ 2 * α)) ^ r) /
          ((4 : ℝ) ^ r * α ^ r * β ^ r * n ^ (2 * r) * L ^ (2 * r) * (L ^ 2 * β + n ^ 2 * α)) := by
      rw [h4α, h4β]
      have hLn_pow : (L ^ 2 * β) ^ r = L ^ (2 * r) * β ^ r := by
        rw [mul_pow, ← pow_mul]
      have hnα_pow : (-(n ^ 2 * α)) ^ r = (-1 : ℝ) ^ r * n ^ (2 * r) * α ^ r := by
        calc (-(n ^ 2 * α)) ^ r = ((-1 : ℝ) * n ^ 2 * α) ^ r := by ring_nf
          _ = (-1 : ℝ) ^ r * (n ^ 2) ^ r * α ^ r := by rw [mul_pow, mul_pow]
          _ = (-1 : ℝ) ^ r * n ^ (2 * r) * α ^ r := by rw [← pow_mul]
      have hden_comm : n ^ 2 * α + L ^ 2 * β = L ^ 2 * β + n ^ 2 * α := add_comm _ _
      rw [hden_comm, hLn_pow, hnα_pow]
      have hden_c_ne : L ^ 2 * β + n ^ 2 * α ≠ 0 := by linarith
      field_simp [hm1_ne, h4_ne, hαr_ne, hβr_ne, hn2r_ne, hL2r_ne, hden_c_ne]
      ring_nf
      rw [show (-1 : ℝ) ^ (r * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow]]
      ring
    rw [hlhs_combine, hfac]
    have hden_c_ne : L ^ 2 * β + n ^ 2 * α ≠ 0 := by positivity
    have hcancel :
        (L ^ 2 * β + n ^ 2 * α) *
            (∑ j ∈ Finset.range r, (L ^ 2 * β) ^ (r - 1 - j) * (-(n ^ 2 * α)) ^ j) /
          ((4 : ℝ) ^ r * α ^ r * β ^ r * n ^ (2 * r) * L ^ (2 * r) * (L ^ 2 * β + n ^ 2 * α)) =
        (∑ j ∈ Finset.range r, (L ^ 2 * β) ^ (r - 1 - j) * (-(n ^ 2 * α)) ^ j) /
          ((4 : ℝ) ^ r * α ^ r * β ^ r * n ^ (2 * r) * L ^ (2 * r)) := by
      field_simp [h4_ne, hαr_ne, hβr_ne, hn2r_ne, hL2r_ne, hden_c_ne]
    rw [hcancel, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h_α_split : α ^ r = α ^ (r - j) * α ^ j := by
      rw [← pow_add]; congr 1; omega
    have h_β_split : β ^ r = β ^ (r - 1 - j) * β ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have h_n_split : n ^ (2 * r) = n ^ (2 * (r - j)) * (n ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h_L_split : L ^ (2 * r) = (L ^ 2) ^ (r - 1 - j) * L ^ (2 * (j + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h_num_j : (L ^ 2 * β) ^ (r - 1 - j) * (-(n ^ 2 * α)) ^ j =
        (-1 : ℝ) ^ j * (L ^ 2) ^ (r - 1 - j) * β ^ (r - 1 - j) * (n ^ 2) ^ j * α ^ j := by
      have hneg : (-(n ^ 2 * α)) ^ j = (-1 : ℝ) ^ j * (n ^ 2) ^ j * α ^ j := by
        calc (-(n ^ 2 * α)) ^ j = ((-1 : ℝ) * n ^ 2 * α) ^ j := by ring_nf
          _ = (-1 : ℝ) ^ j * (n ^ 2) ^ j * α ^ j := by rw [mul_pow, mul_pow]
      rw [mul_pow, hneg]
      ring
    rw [h_num_j, h_α_split, h_β_split, h_n_split, h_L_split]
    have hα1 : α ^ (r - j) ≠ 0 := pow_ne_zero _ hα.ne'
    have hα2 : α ^ j ≠ 0 := pow_ne_zero _ hα.ne'
    have hβ1 : β ^ (r - 1 - j) ≠ 0 := pow_ne_zero _ hβ.ne'
    have hβ2 : β ^ (j + 1) ≠ 0 := pow_ne_zero _ hβ.ne'
    have hn1 : n ^ (2 * (r - j)) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    have hn2 : (n ^ 2) ^ j ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hn_pos.ne')
    have hL1 : (L ^ 2) ^ (r - 1 - j) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hL_pos.ne')
    have hL2 : L ^ (2 * (j + 1)) ≠ 0 := pow_ne_zero _ hL_pos.ne'
    field_simp [h4_ne, hα1, hα2, hβ1, hβ2, hn1, hn2, hL1, hL2]
  -- Evaluate the double series difference into a finite sum of products of even zeta values
  have h_double_diff :
      ((4 * α) ^ r)⁻¹ * (∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ) -
        ((-(4 * β)) ^ r)⁻¹ * (∑' m : ℕ, ∑' ℓ : ℕ, kernelU β α r ℓ m) =
      ∑ j ∈ Finset.range r,
        ((4 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ j / (α ^ (r - j) * β ^ (j + 1)) *
          (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * (r - j))) *
          (∑' ℓ : ℕ, 1 / ((ℓ : ℝ) + 1) ^ (2 * (j + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_sub (houter_α.mul_left _) (houter_β_swapped.mul_left _)]
    have h_inner_eq : ∀ m : ℕ,
        ((4 * α) ^ r)⁻¹ * (∑' ℓ : ℕ, kernelU α β r m ℓ) -
          ((-(4 * β)) ^ r)⁻¹ * (∑' ℓ : ℕ, kernelU β α r ℓ m) =
        ∑ j ∈ Finset.range r,
          (((4 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ j / (α ^ (r - j) * β ^ (j + 1)) *
            (1 / ((m : ℝ) + 1) ^ (2 * (r - j)))) *
          (∑' ℓ : ℕ, 1 / ((ℓ : ℝ) + 1) ^ (2 * (j + 1))) := by
      intro m
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_sub ((hrow_α m).mul_left _) ((hcol_β m).mul_left _)]
      simp_rw [h_pt_diff m]
      rw [Summable.tsum_finsetSum (fun j hj => by
        rw [Finset.mem_range] at hj
        exact (summable_inv_pow_shift (by omega : 1 < 2 * (j + 1))).mul_left _)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← tsum_mul_left]
    simp_rw [h_inner_eq]
    rw [Summable.tsum_finsetSum (fun j hj => by
      rw [Finset.mem_range] at hj
      exact ((summable_inv_pow_shift (by omega : 1 < 2 * (r - j))).mul_left _).mul_right _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [tsum_mul_right, tsum_mul_left]
  -- Assemble all r + 2 terms
  let Bterm : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * ((bernoulli (2 * k) : ℚ) : ℝ)
      * ((bernoulli (2 * (r + 1 - k)) : ℚ) : ℝ)
      * α ^ (r + 1 - k) * β ^ k
      / (((Nat.factorial (2 * k) : ℕ) : ℝ)
          * ((Nat.factorial (2 * (r + 1 - k)) : ℕ) : ℝ))
  have hlhs_expand :
      ((4 * α) ^ r)⁻¹ *
          (1 / (2 * α) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)) +
            ∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ) -
        ((-(4 * β)) ^ r)⁻¹ *
          (1 / (2 * β) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)) +
            ∑' m : ℕ, ∑' ℓ : ℕ, kernelU β α r ℓ m) =
      (-((-(4 * β)) ^ r)⁻¹ * (1 / (2 * β) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)))) +
        (((4 * α) ^ r)⁻¹ * (∑' m : ℕ, ∑' ℓ : ℕ, kernelU α β r m ℓ) -
          ((-(4 * β)) ^ r)⁻¹ * (∑' m : ℕ, ∑' ℓ : ℕ, kernelU β α r ℓ m)) +
        (((4 * α) ^ r)⁻¹ * (1 / (2 * α) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2)))) := by
    ring
  rw [hlhs_expand, h_double_diff]
  -- Split RHS -∑ k ∈ range (r + 2), Bterm k into -Bterm 0 - (∑ j ∈ range r, Bterm (r - j)) - Bterm (r + 1)
  have hrhs_split :
      (∑ k ∈ Finset.range (r + 2), Bterm k) =
        Bterm 0 + (∑ j ∈ Finset.range r, Bterm (r - j)) + Bterm (r + 1) := by
    have h1 := Finset.sum_range_succ' Bterm (r + 1)
    have h2 := Finset.sum_range_succ (fun i => Bterm (i + 1)) r
    have hrefl := (Finset.sum_range_reflect (fun i => Bterm (i + 1)) r).symm
    have hrefl_eq : (∑ j ∈ Finset.range r, Bterm (r - 1 - j + 1)) =
        ∑ j ∈ Finset.range r, Bterm (r - j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      congr 1
      omega
    rw [hrefl_eq] at hrefl
    linarith [h1, h2, hrefl]
  change _ = -∑ k ∈ Finset.range (r + 2), Bterm k
  rw [hrhs_split]
  have hpi_pow : ∀ q : ℕ, Real.pi ^ (2 * q) = α ^ q * β ^ q := by
    intro q
    rw [pow_mul, ← hαβ, mul_pow]
  -- 1. Match k = 0 term with β-boundary term
  have h_k0 :
      -((-(4 * β)) ^ r)⁻¹ * (1 / (2 * β) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2))) =
        -Bterm 0 := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, tsum_zeta_even_shift (by omega : 1 ≤ r + 1),
      hpi_pow (r + 1)]
    dsimp [Bterm]
    simp only [bernoulli_zero, Rat.cast_one, Nat.cast_one, pow_zero, one_mul, mul_one]
    have h4β : (-(4 * β)) ^ r = (-1 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) * β ^ r := by
      calc (-(4 * β)) ^ r = (-1 : ℝ) ^ r * (4 : ℝ) ^ r * β ^ r := by
            calc (-(4 * β)) ^ r = ((-1 : ℝ) * (4 * β)) ^ r := by ring_nf
              _ = (-1 : ℝ) ^ r * (4 : ℝ) ^ r * β ^ r := by rw [mul_pow, mul_pow]; ring
        _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) * β ^ r := by
            rw [pow_mul (2 : ℝ) 2 r]; norm_num
    have h2pow : (2 : ℝ) ^ (2 * (r + 1) - 1) = 2 * (2 : ℝ) ^ (2 * r) := by
      have he : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [he, pow_succ]; ring
    have hm1 : (-1 : ℝ) ^ (r + 1 + 1) = (-1 : ℝ) ^ r := by
      rw [pow_add (-1 : ℝ) r 2]; norm_num
    rw [h4β, h2pow, hm1]
    have hβ_pow : β ^ (r + 1) = β * β ^ r := by rw [pow_succ]; ring
    rw [hβ_pow]
    have hm1_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have h2_ne : (2 : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hβr_ne : β ^ r ≠ 0 := pow_ne_zero r hβ.ne'
    have hfac_ne : (((2 * (r + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm1_ne, h2_ne, hβ_ne, hβr_ne, hfac_ne]
  -- 2. Match k = r + 1 term with α-boundary term
  have h_kr1 :
      ((4 * α) ^ r)⁻¹ * (1 / (2 * α) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * r + 2))) =
        -Bterm (r + 1) := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, tsum_zeta_even_shift (by omega : 1 ≤ r + 1),
      hpi_pow (r + 1)]
    dsimp [Bterm]
    simp only [Nat.sub_self, mul_zero, bernoulli_zero, Rat.cast_one, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one]
    have h4α : (4 * α) ^ r = (2 : ℝ) ^ (2 * r) * α ^ r := by
      rw [mul_pow, pow_mul (2 : ℝ) 2 r]; norm_num
    have h2pow : (2 : ℝ) ^ (2 * (r + 1) - 1) = 2 * (2 : ℝ) ^ (2 * r) := by
      have he : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [he, pow_succ]; ring
    have hm1 : (-1 : ℝ) ^ (r + 1 + 1) = -(-1 : ℝ) ^ (r + 1) := by
      rw [pow_succ (-1 : ℝ) (r + 1)]; ring
    have hα_pow : α ^ (r + 1) = α * α ^ r := by rw [pow_succ]; ring
    rw [h4α, h2pow, hm1, hα_pow]
    have h2_ne : (2 : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hα_ne : α ≠ 0 := hα.ne'
    have hαr_ne : α ^ r ≠ 0 := pow_ne_zero r hα.ne'
    have hfac_ne : (((2 * (r + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2_ne, hα_ne, hαr_ne, hfac_ne]
  -- 3. Match middle sum j ∈ range r with -∑ j ∈ range r, Bterm (r - j)
  have h_mid :
      (∑ j ∈ Finset.range r,
        ((4 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ j / (α ^ (r - j) * β ^ (j + 1)) *
          (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * (r - j))) *
          (∑' ℓ : ℕ, 1 / ((ℓ : ℝ) + 1) ^ (2 * (j + 1)))) =
      -∑ j ∈ Finset.range r, Bterm (r - j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [tsum_zeta_even_shift (by omega : 1 ≤ r - j),
      tsum_zeta_even_shift (by omega : 1 ≤ j + 1),
      hpi_pow (r - j), hpi_pow (j + 1)]
    dsimp [Bterm]
    have hsub_eq : r + 1 - (r - j) = j + 1 := by omega
    rw [hsub_eq]
    have h4_eq : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * (r - j) - 1) * (2 : ℝ) ^ (2 * (j + 1) - 1) := by
      calc (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by rw [pow_mul (2 : ℝ) 2 r]; norm_num
        _ = (2 : ℝ) ^ ((2 * (r - j) - 1) + (2 * (j + 1) - 1)) := by congr 1; omega
        _ = (2 : ℝ) ^ (2 * (r - j) - 1) * (2 : ℝ) ^ (2 * (j + 1) - 1) := pow_add _ _ _
    have hs1 : (-1 : ℝ) ^ (r - j + 1) = -(-1 : ℝ) ^ (r - j) := by
      rw [pow_succ]; ring
    have hs2 : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
      rw [pow_add (-1 : ℝ) j 2]; norm_num
    rw [h4_eq, hs1, hs2]
    have h2a_ne : (2 : ℝ) ^ (2 * (r - j) - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2b_ne : (2 : ℝ) ^ (2 * (j + 1) - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hα_ne : α ^ (r - j) ≠ 0 := pow_ne_zero _ hα.ne'
    have hβ_ne : β ^ (j + 1) ≠ 0 := pow_ne_zero _ hβ.ne'
    have hf1_ne : (((2 * (r - j)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2_ne : (((2 * (j + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2a_ne, h2b_ne, hα_ne, hβ_ne, hf1_ne, hf2_ne]
    ring_nf
    rw [show (-1 : ℝ) ^ (j * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow]]
    ring
  rw [h_k0, h_kr1, h_mid]
  ring
