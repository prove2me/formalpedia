-- Prove2me | solution 1 for LindelofHypothesis.lindelof_iff_moments
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T12:43:24.436748+00:00
-- url     : https://prove2.me/submissions/e3eb6edf-d105-4593-8950-b115f5e66374

import Mathlib
import Definitions.hex_6e.hex_00.Def_RiemannVonMangoldt_ZeroCounts
import Definitions.hex_23.hex_b5.Def_LindelofHypothesis_GrowthAndZeroCounts
import Theorems.hex_5b.hex_46.Thm_MasulloRH_zeta_iterated_deriv_bound_right_half_strip
import Theorems.hex_e7.hex_ad.Thm_Zeta23_RvM_riemannZeta_linear_growth

open Complex Filter Asymptotics
open scoped ENNReal

/-!
# Lindelöf ⇔ all moments on the critical line are `O(T^ε)`

Write `Z t = ζ(1/2 + it)`.

* (→) A pointwise bound `‖Z t‖ ≤ C t^{ε/2k}` for large `t`, plus boundedness of `Z` on a compact
  initial segment, gives `‖Z t‖^{2k} ≤ K T^ε` on `[0, T]`; integrate.
* (←) Large values persist. With `M = ‖Z t‖`, the bounds `‖ζ'‖ ≤ 16(‖s‖+1)` and `M ≤ 9t/2` show
  `‖Z u‖ ≥ M/2` for `u ∈ [t, t + M/(80t)] ⊆ [0, 2t]`, so the moment bound at `T = 2t` with exponent
  `1` gives `M^{2k+1} ≤ A t³`. Taking `2k + 1 ≥ 3/ε` gives `M ≪ t^ε`.
-/

namespace LindelofMoments

lemma crit_ne_one (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma continuous_Z : Continuous fun t : ℝ => riemannZeta (1 / 2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + t * I : ℂ))
    (differentiableAt_riemannZeta (crit_ne_one t)).continuousAt (by fun_prop)

lemma norm_crit_le (u : ℝ) (hu : 0 ≤ u) : ‖(1 / 2 + u * I : ℂ)‖ ≤ 1 / 2 + u := by
  calc ‖(1 / 2 + u * I : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(u * I : ℂ)‖ := norm_add_le _ _
    _ = 1 / 2 + u := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
      norm_num

/-- `ζ'` on the critical line grows at most linearly. -/
lemma deriv_bound (u : ℝ) (hu : 2 ≤ u) :
    ‖deriv riemannZeta (1 / 2 + u * I)‖ ≤ 16 * (u + 3 / 2) := by
  have h := MasulloRH.zeta_iterated_deriv_bound_right_half_strip 1 (1 / 2 + u * I)
    (by simp) (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)]; linarith)
  rw [iteratedDeriv_one] at h
  have hn := norm_crit_le u (by linarith)
  norm_num at h
  linarith

lemma hasDerivAt_Z (u : ℝ) :
    HasDerivAt (fun t : ℝ => riemannZeta (1 / 2 + t * I))
      (deriv riemannZeta (1 / 2 + u * I) * I) u := by
  have hg : HasDerivAt (fun t : ℝ => (1 / 2 + t * I : ℂ)) I u := by
    simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)
  exact (differentiableAt_riemannZeta (crit_ne_one u)).hasDerivAt.comp u hg

/-- Lipschitz bound for `Z` on `[t, t + 1]`, `t ≥ 2`. -/
lemma Z_sub_le (t : ℝ) (ht : 2 ≤ t) (u : ℝ) (hu : u ∈ Set.Icc t (t + 1)) :
    ‖riemannZeta (1 / 2 + u * I) - riemannZeta (1 / 2 + t * I)‖ ≤ 16 * (t + 5 / 2) * (u - t) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => riemannZeta (1 / 2 + t * I))
    (fun x _ => (hasDerivAt_Z x).hasDerivWithinAt) (fun x hx => ?_) u hu
  rw [norm_mul, Complex.norm_I, mul_one]
  have := deriv_bound x (by linarith [hx.1])
  linarith [hx.2]

/-- A moment bound with exponent `1` forces `‖Z t‖^{2k+1} ≪ t³`. -/
lemma pow_le_of_moment (k : ℕ) (C T₀ : ℝ)
    (hmom : ∀ T ≥ T₀, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ 2)
    (t : ℝ) (ht : 3 ≤ t) (htT : T₀ ≤ t) :
    ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k + 1) ≤ 320 * 4 ^ k * C * t ^ 3 := by
  set M := ‖riemannZeta (1 / 2 + t * I)‖ with hMdef
  set g : ℝ → ℝ := fun u => ‖riemannZeta (1 / 2 + u * I)‖ ^ (2 * k) with hg
  have ht0 : 0 < t := by linarith
  have hM0 : 0 ≤ M := norm_nonneg _
  -- a priori bound `M ≤ 9t/2`
  have hMt : M ≤ 9 / 2 * t := by
    have h := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 2) (by norm_num)
      (s := 1 / 2 + t * I) (by simp) (by simp [abs_of_pos ht0]; linarith)
    simp [abs_of_pos ht0] at h
    norm_num at h
    linarith
  set h := M / (80 * t) with hh
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith
  -- `Z` stays above `M/2` on `[t, t + h]`
  have hlow : ∀ u ∈ Set.Icc t (t + h), (M / 2) ^ (2 * k) ≤ g u := by
    intro u hu
    have hd := Z_sub_le t (by linarith) u ⟨hu.1, by linarith [hu.2]⟩
    have hb : 16 * (t + 5 / 2) * (u - t) ≤ M / 2 := by
      have h1 : 16 * (t + 5 / 2) ≤ 40 * t := by linarith
      have h2 : u - t ≤ h := by linarith [hu.2]
      have h3 : 0 ≤ u - t := by linarith [hu.1]
      calc 16 * (t + 5 / 2) * (u - t) ≤ 40 * t * h := by
            apply mul_le_mul h1 h2 h3 (by positivity)
        _ = M / 2 := by rw [hh]; field_simp; ring
    have htri : M ≤ ‖riemannZeta (1 / 2 + u * I)‖ +
        ‖riemannZeta (1 / 2 + u * I) - riemannZeta (1 / 2 + t * I)‖ := by
      rw [hMdef]
      calc ‖riemannZeta (1 / 2 + t * I)‖
          = ‖riemannZeta (1 / 2 + u * I) -
              (riemannZeta (1 / 2 + u * I) - riemannZeta (1 / 2 + t * I))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hgc : Continuous g := (continuous_Z.norm).pow _
  have hgi : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b => hgc.intervalIntegrable a b
  have hI1 : h * (M / 2) ^ (2 * k) ≤ ∫ u in t..(t + h), g u := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
      (intervalIntegrable_const) (hgi t (t + h)) hlow
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  have hI2 : ∫ u in t..(t + h), g u ≤ ∫ u in (0 : ℝ)..(2 * t), g u :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun u => by positivity) (hgi 0 (2 * t))
  have hI3 : ∫ u in (0 : ℝ)..(2 * t), g u ≤ C * (2 * t) ^ 2 := hmom (2 * t) (by linarith)
  have key : M / (80 * t) * (M ^ (2 * k) / 4 ^ k) ≤ 4 * C * t ^ 2 := by
    have e : (M / 2) ^ (2 * k) = M ^ (2 * k) / 4 ^ k := by
      rw [div_pow, pow_mul, pow_mul]; norm_num
    rw [← e, ← hh]
    nlinarith
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at key
  rw [pow_succ]
  nlinarith

theorem forward (hL : RiemannVonMangoldt.LindelofHypothesis) (k : ℕ) (hk : 0 < k) (ε : ℝ)
    (hε : 0 < ε) :
    (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k))
      =O[atTop] (fun T : ℝ => T ^ ε) := by
  set δ := ε / (2 * k) with hδ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC⟩ := (hL δ hδ0).bound
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hC
  set T₂ := max T₁ 1
  have hT₂ : (0 : ℝ) ≤ T₂ := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T₂)).exists_bound_of_continuousOn
    continuous_Z.continuousOn
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, hT₂⟩)
  refine IsBigO.of_bound ((B + |C|) ^ (2 * k)) ?_
  filter_upwards [eventually_ge_atTop T₂] with T hT
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hTδ : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ0.le
  have hpow : ((B + |C|) * T ^ δ) ^ (2 * k) = (B + |C|) ^ (2 * k) * T ^ ε := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ δ), ← Real.rpow_mul hT0.le]
    congr 2
    rw [hδ]; push_cast; field_simp
  have hpt : ∀ x ∈ Set.uIoc 0 T, ‖‖riemannZeta (1 / 2 + x * I)‖ ^ (2 * k)‖ ≤
      (B + |C|) ^ (2 * k) * T ^ ε := by
    intro x hx
    rw [Set.uIoc_of_le hT0.le] at hx
    have hZ : ‖riemannZeta (1 / 2 + x * I)‖ ≤ (B + |C|) * T ^ δ := by
      rcases le_or_gt x T₂ with hx2 | hx2
      · calc ‖riemannZeta (1 / 2 + x * I)‖ ≤ B := hB x ⟨hx.1.le, hx2⟩
          _ ≤ B * T ^ δ := le_mul_of_one_le_right hB0 hTδ
          _ ≤ (B + |C|) * T ^ δ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
      · have h := hT₁ x (le_trans (le_max_left _ _) hx2.le)
        rw [Real.norm_eq_abs (x ^ δ), abs_of_nonneg (Real.rpow_nonneg hx.1.le _)] at h
        calc ‖riemannZeta (1 / 2 + x * I)‖ ≤ C * x ^ δ := h
          _ ≤ |C| * x ^ δ := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hx.1.le _)
          _ ≤ |C| * T ^ δ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2 hδ0.le) (abs_nonneg C)
          _ ≤ (B + |C|) * T ^ δ := by gcongr; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hpow]
    exact pow_le_pow_left₀ (norm_nonneg _) hZ _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hT0] at hint
  rw [norm_mul, Real.norm_eq_abs (1 / T), abs_of_pos (by positivity),
    Real.norm_eq_abs (T ^ ε), abs_of_pos (Real.rpow_pos_of_pos hT0 _)]
  calc 1 / T * ‖∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)‖
      ≤ 1 / T * ((B + |C|) ^ (2 * k) * T ^ ε * T) := by gcongr
    _ = (B + |C|) ^ (2 * k) * T ^ ε := by field_simp

theorem backward
    (hM : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k))
        =O[atTop] (fun T : ℝ => T ^ ε)) :
    RiemannVonMangoldt.LindelofHypothesis := by
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 3 / ε ≤ k := exists_nat_ge _
  obtain ⟨C, hC⟩ := (hM (k + 1) (Nat.succ_pos _) 1 one_pos).bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hC
  have hmom : ∀ T ≥ max T₀ 1, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * (k + 1)) ≤
      C * T ^ 2 := by
    intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
    have h := hT₀ T (le_trans (le_max_left _ _) hT)
    rw [Real.rpow_one, norm_mul, Real.norm_eq_abs (1 / T), abs_of_pos (by positivity),
      Real.norm_eq_abs T, abs_of_pos hT0] at h
    have h2 := Real.le_norm_self
      (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * (k + 1)))
    rw [one_div, inv_mul_le_iff₀ hT0] at h
    nlinarith
  set n := 2 * (k + 1) + 1 with hn
  set A := 320 * 4 ^ (k + 1) * C
  refine IsBigO.of_bound (A ^ ((n : ℝ)⁻¹)) ?_
  filter_upwards [eventually_ge_atTop (max (max T₀ 1) 3)] with t ht
  have ht3 : 3 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith
  have hpow := pow_le_of_moment (k + 1) C (max T₀ 1) hmom t ht3 (le_trans (le_max_left _ _) ht)
  have hA : 0 ≤ A := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : A * t ^ 3 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    have := pow_nonneg (norm_nonneg (riemannZeta (1 / 2 + t * I))) n
    linarith
  have hnε : 3 / (n : ℝ) ≤ ε := by
    have hn0 : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hε] at hk
    have : (k : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    nlinarith
  rw [Real.norm_eq_abs (t ^ ε), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  calc ‖riemannZeta (1 / 2 + t * I)‖
      = (‖riemannZeta (1 / 2 + t * I)‖ ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)).symm
    _ ≤ (A * t ^ 3) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = A ^ ((n : ℝ)⁻¹) * t ^ (3 / (n : ℝ)) := by
        rw [Real.mul_rpow hA (by positivity), ← Real.rpow_natCast t 3, ← Real.rpow_mul ht0.le]
        norm_num [div_eq_mul_inv]
    _ ≤ A ^ ((n : ℝ)⁻¹) * t ^ ε := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t) hnε) (by positivity)

end LindelofMoments

theorem solution :
    RiemannVonMangoldt.LindelofHypothesis ↔
      ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
        (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k))
          =O[atTop] (fun T : ℝ => T ^ ε) :=
  ⟨fun hL k hk ε hε => LindelofMoments.forward hL k hk ε hε, LindelofMoments.backward⟩
