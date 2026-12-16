-- Prove2me | solution 1 for Chemotaxis.Paper1.four_profile_secant_relative_increment_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:59:19.946827+00:00
-- url     : https://prove2.me/submissions/3cbdc671-efe1-4fb1-909e-9ea00f7a6112

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
/-- For powers at least one, the canonical coefficient agrees with the
literal segment integral in the paper. -/
theorem integralMeanCoefficient_eq
    {beta s r : ℝ} (hbeta : 1 ≤ beta) :
    integralMeanCoefficient beta s r =
      meanCoefficient beta s r := by
  let path : ℝ → ℝ := fun tau => r + tau * (s - r)
  let pathDeriv : ℝ → ℝ := fun tau =>
    (beta * path tau ^ (beta - 1)) * (s - r)
  have hpath : ∀ tau : ℝ, HasDerivAt path (s - r) tau := by
    intro tau
    dsimp [path]
    convert (hasDerivAt_const tau r).add
      ((hasDerivAt_id tau).mul_const (s - r)) using 1 <;> (try rfl)
    ring
  have hderiv : ∀ tau ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => path z ^ beta) (pathDeriv tau) tau := by
    intro tau _htau
    dsimp [pathDeriv]
    convert (hpath tau).rpow_const (Or.inr hbeta) using 1; ring
  have hpath_cont : Continuous path := by
    dsimp [path]
    fun_prop
  have hpow_cont : Continuous (fun tau => path tau ^ (beta - 1)) :=
    hpath_cont.rpow_const (fun _ => Or.inr (by linarith))
  have hint : IntervalIntegrable pathDeriv MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [pathDeriv]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul :
      integralMeanCoefficient beta s r * (s - r) =
        s ^ beta - r ^ beta := by
    rw [integralMeanCoefficient]
    rw [← intervalIntegral.integral_mul_const]
    convert hftc using 1
    · apply intervalIntegral.integral_congr
      intro tau _htau
      dsimp [pathDeriv, path]
      congr 2
      ring_nf
    · dsimp [path]
      ring_nf
  by_cases hsr : s = r
  · subst r
    rw [integralMeanCoefficient, meanCoefficient, if_pos rfl]
    have hfun :
        (fun tau : ℝ =>
          beta * (tau * s + (1 - tau) * s) ^ (beta - 1)) =
          fun _tau : ℝ => beta * s ^ (beta - 1) := by
      funext tau
      congr 2
      ring
    rw [hfun, intervalIntegral.integral_const]
    simp
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    rw [hmul, meanCoefficient_mul_sub]
/-- For a sublinear positive power, the singular secant coefficient becomes
bounded after multiplication by its positive reference point.  This is the
algebraic cancellation used in Paper 1 (5.23). -/
theorem meanCoefficient_abs_mul_right_le_rpow
    {beta s r : ℝ} (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1)
    (hs : 0 ≤ s) (hr : 0 < r) :
    |meanCoefficient beta s r| * r ≤ r ^ beta := by
  have hr0 : 0 ≤ r := hr.le
  have hrpow_pos : 0 < r ^ beta := Real.rpow_pos_of_pos hr _
  by_cases hsr : s = r
  · subst s
    rw [meanCoefficient, if_pos rfl, abs_of_nonneg
      (mul_nonneg hbeta0.le (Real.rpow_nonneg hr0 _))]
    have hmul : r * r ^ (beta - 1) = r ^ beta := by
      calc
        r * r ^ (beta - 1) = r ^ (1 : ℝ) * r ^ (beta - 1) := by
          rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + (beta - 1)) :=
          (Real.rpow_add hr 1 (beta - 1)).symm
        _ = r ^ beta := by ring_nf
    rw [mul_assoc, mul_comm (r ^ (beta - 1)) r, hmul]
    simpa using
      (mul_le_mul_of_nonneg_right hbeta1 (Real.rpow_nonneg hr0 beta))
  · rw [meanCoefficient, if_neg hsr]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · have hpow_le : s ^ beta ≤ r ^ beta :=
        Real.rpow_le_rpow hs hlt.le hbeta0.le
      have hrewrite : (s ^ beta - r ^ beta) / (s - r) =
          (r ^ beta - s ^ beta) / (r - s) := by
        field_simp [sub_ne_zero.mpr hsr, sub_ne_zero.mpr (Ne.symm hsr)]
        ring
      rw [hrewrite]
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le)
        (sub_nonneg.mpr hlt.le)), div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hlt)).2
      have hq0 : 0 ≤ s / r := div_nonneg hs hr0
      have hq1 : s / r ≤ 1 := (div_le_one hr).2 hlt.le
      have hqpow : s / r ≤ (s / r) ^ beta :=
        Real.self_le_rpow_of_le_one hq0 hq1 hbeta1
      rw [Real.div_rpow hs hr0] at hqpow
      have hcross : s * r ^ beta ≤ s ^ beta * r :=
        (div_le_div_iff₀ hr hrpow_pos).1 hqpow
      nlinarith
    · have hpow_le : r ^ beta ≤ s ^ beta :=
        Real.rpow_le_rpow hr0 hgt.le hbeta0.le
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le)
        (sub_nonneg.mpr hgt.le))]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hgt)).2
      have hq1 : 1 ≤ s / r := by
        apply (le_div_iff₀ hr).2
        simpa using hgt.le
      have hqpow : (s / r) ^ beta ≤ s / r :=
        Real.rpow_le_self_of_one_le hq1 hbeta1
      rw [Real.div_rpow hs hr0] at hqpow
      have hcross : s ^ beta * r ≤ s * r ^ beta :=
        (div_le_div_iff₀ hrpow_pos hr).1 hqpow
      nlinarith
end Chemotaxis.Paper1
end
end

open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {m M B h a2 b2 a1 b1 : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤ B * (tau * b2 + (1 - tau) * b1)) :
    |meanCoefficient m a2 a1 -
        meanCoefficient m b2 b1| * |(b2 - b1) / h| ≤
      m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by
  let au : ℝ → ℝ := fun tau => tau * a2 + (1 - tau) * a1
  let bu : ℝ → ℝ := fun tau => tau * b2 + (1 - tau) * b1
  let qbase : ℝ := (b2 - b1) / h
  let C : ℝ := m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|)
  have hm : 1 ≤ m := hm1.le
  have hq0 : 0 < m - 1 := by linarith
  have hq1 : m - 1 ≤ 1 := by linarith
  have hm0 : 0 ≤ m := le_trans zero_le_one hm
  have hMq0 : 0 ≤ M ^ (m - 1) := Real.rpow_nonneg hM _
  have hsum0 : 0 ≤ |a1 - b1| + |a2 - b2| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hseg (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      au tau ∈ Set.Icc (0 : ℝ) M ∧
        bu tau ∈ Set.Icc (0 : ℝ) M ∧ 0 < bu tau := by
    have hau := (convex_Icc (0 : ℝ) M).add_smul_sub_mem ha1 ha2 htau
    have hbu := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hb1 hb2 htau
    have hau' : au tau ∈ Set.Icc (0 : ℝ) M := by
      have heq : au tau = a1 + tau * (a2 - a1) := by
        dsimp [au]
        ring
      rw [heq]
      exact hau
    have hbu' : bu tau ∈ Set.Icc (0 : ℝ) M := by
      have heq : bu tau = b1 + tau * (b2 - b1) := by
        dsimp [bu]
        ring
      rw [heq]
      exact hbu
    have hbminpos : 0 < min b1 b2 := lt_min hb1pos hb2pos
    have hb1min : b1 ∈ Set.Icc (min b1 b2) M :=
      ⟨min_le_left _ _, hb1.2⟩
    have hb2min : b2 ∈ Set.Icc (min b1 b2) M :=
      ⟨min_le_right _ _, hb2.2⟩
    have hbumin :=
      (convex_Icc (min b1 b2) M).add_smul_sub_mem hb1min hb2min htau
    have hbumin' : min b1 b2 ≤ bu tau := by
      have heq : bu tau = b1 + tau * (b2 - b1) := by
        dsimp [bu]
        ring
      rw [heq]
      exact hbumin.1
    exact ⟨hau', hbu', lt_of_lt_of_le hbminpos hbumin'⟩
  have hwu (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |au tau - bu tau| ≤ |a1 - b1| + |a2 - b2| := by
    have ht0 : 0 ≤ tau := htau.1
    have ht1 : tau ≤ 1 := htau.2
    have h1t0 : 0 ≤ 1 - tau := sub_nonneg.mpr ht1
    calc
      |au tau - bu tau| =
          |tau * (a2 - b2) + (1 - tau) * (a1 - b1)| := by
            congr 1
            dsimp [au, bu]
            ring
      _ ≤ |tau * (a2 - b2)| + |(1 - tau) * (a1 - b1)| :=
        abs_add_le _ _
      _ = tau * |a2 - b2| + (1 - tau) * |a1 - b1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t0]
      _ ≤ |a2 - b2| + |a1 - b1| := by
        exact add_le_add
          (mul_le_of_le_one_left (abs_nonneg _) ht1)
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      _ = |a1 - b1| + |a2 - b2| := add_comm _ _
  have hpoint (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |m * (au tau ^ (m - 1) - bu tau ^ (m - 1)) * qbase| ≤ C := by
    rcases hseg tau htau with ⟨hau, hbu, hbupos⟩
    have hcoef := meanCoefficient_abs_mul_right_le_rpow
      (beta := m - 1) (s := au tau) (r := bu tau)
      hq0 hq1 hau.1 hbupos
    have hpowid := meanCoefficient_mul_sub (m - 1) (au tau) (bu tau)
    have habspow :
        |au tau ^ (m - 1) - bu tau ^ (m - 1)| =
          |meanCoefficient (m - 1) (au tau) (bu tau)| *
            |au tau - bu tau| := by
      rw [← hpowid, abs_mul]
    have hbuq : bu tau ^ (m - 1) ≤ M ^ (m - 1) :=
      Real.rpow_le_rpow hbu.1 hbu.2 hq0.le
    have hrel : |qbase| ≤ B * bu tau := by
      simpa [qbase, bu] using hrelative tau htau
    rw [abs_mul, abs_mul, abs_of_nonneg hm0, habspow]
    dsimp [C]
    calc
      m * (|meanCoefficient (m - 1) (au tau) (bu tau)| *
          |au tau - bu tau|) * |qbase| =
          m * (|meanCoefficient (m - 1) (au tau) (bu tau)| *
            bu tau) * |au tau - bu tau| * (|qbase| / bu tau) := by
              field_simp [ne_of_gt hbupos]
      _ ≤ m * (|meanCoefficient (m - 1) (au tau) (bu tau)| *
            bu tau) * |au tau - bu tau| * B := by
          have hdiv : |qbase| / bu tau ≤ B := (div_le_iff₀ hbupos).2 <| by
            simpa [mul_comm] using hrel
          gcongr
      _ ≤ m * (bu tau ^ (m - 1)) * |au tau - bu tau| * B := by
          gcongr
      _ ≤ m * (M ^ (m - 1)) *
            (|a1 - b1| + |a2 - b2|) * B := by
          gcongr
          exact hwu tau htau
      _ = m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by ring
  have hinta : IntervalIntegrable
      (fun tau : ℝ => m * au tau ^ (m - 1)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [au]
      fun_prop
    · intro _
      exact Or.inr hq0.le
  have hintb : IntervalIntegrable
      (fun tau : ℝ => m * bu tau ^ (m - 1)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [bu]
      fun_prop
    · intro _
      exact Or.inr hq0.le
  have hcoefint :
      meanCoefficient m a2 a1 - meanCoefficient m b2 b1 =
        ∫ tau : ℝ in 0..1,
          (m * (au tau ^ (m - 1) - bu tau ^ (m - 1))) := by
    rw [← integralMeanCoefficient_eq hm,
      ← integralMeanCoefficient_eq hm]
    unfold integralMeanCoefficient
    rw [← intervalIntegral.integral_sub hinta hintb]
    apply intervalIntegral.integral_congr
    intro tau _htau
    dsimp [au, bu]
    ring
  have hnorm :
      |∫ tau : ℝ in 0..1,
          (m * (au tau ^ (m - 1) - bu tau ^ (m - 1))) * qbase| ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := C)
        (f := fun tau : ℝ =>
          (m * (au tau ^ (m - 1) - bu tau ^ (m - 1))) * qbase)
        (fun tau htau => by
          rw [Real.norm_eq_abs]
          exact hpoint tau (by
            simpa [Set.uIcc_of_le zero_le_one] using
              (Set.uIoc_subset_uIcc htau))))
  rw [hcoefint]
  rw [← abs_mul, ← intervalIntegral.integral_mul_const]
  exact hnorm
