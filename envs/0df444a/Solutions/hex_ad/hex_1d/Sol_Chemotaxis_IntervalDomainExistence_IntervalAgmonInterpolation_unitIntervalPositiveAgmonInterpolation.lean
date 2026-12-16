-- Prove2me | solution 1 for Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation.unitIntervalPositiveAgmonInterpolation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:18.491267+00:00
-- url     : https://prove2.me/submissions/d749ed4a-eaa0-4656-bf1c-25afc20c801a

import Definitions.hex_5a.hex_09.Def_Chemotaxis_PDE_Interval_IntervalAgmonInterpolation
import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace Chemotaxis.GagliardoNirenberg
open Real
/-- Cauchy-Schwarz for interval integrals, squared form. -/
theorem sq_integral_abs_mul_le
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    (∫ y in (0 : ℝ)..L, |f y * g y|) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set A := ∫ y in (0 : ℝ)..L, f y ^ 2 with hA_def
  set B := ∫ y in (0 : ℝ)..L, |f y * g y| with hB_def
  set C := ∫ y in (0 : ℝ)..L, g y ^ 2 with hC_def
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  -- Discriminant trick: 0 <= ∫(|f| - t|g|)^2 = A - 2tB + t^2C.
  suffices hdisc : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C by
    by_cases hC_pos : 0 < C
    · have h := hdisc (B / C)
      nlinarith [sq_nonneg (B - B / C * C), div_mul_cancel₀ B (ne_of_gt hC_pos)]
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_nn
      rw [hC0, mul_zero]
      suffices hB0 : B = 0 by rw [hB0]; simp
      by_contra hBne
      have hBp : 0 < B := hB_nn.lt_of_ne' hBne
      have h := hdisc ((A + 1) / (2 * B))
      have h2B_ne : (2 : ℝ) * B ≠ 0 := by positivity
      nlinarith [div_mul_cancel₀ (A + 1) h2B_ne]
  intro t
  have heq : ∀ y, (|f y| - t * |g y|) ^ 2 =
      f y ^ 2 - 2 * t * (|f y| * |g y|) + t ^ 2 * g y ^ 2 := by
    intro y
    nlinarith [sq_abs (f y), sq_abs (g y), sq_nonneg (|f y| - t * |g y|)]
  have habs_eq : ∀ y, |f y| * |g y| = |f y * g y| := fun y => (abs_mul _ _).symm
  have h_integrand_eq : ∀ y,
      (|f y| - t * |g y|) ^ 2 =
        f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) := by
    intro y
    rw [heq, habs_eq]
    ring
  have h_int_sq : IntervalIntegrable (fun y => (|f y| - t * |g y|) ^ 2) volume 0 L :=
    (hf_sq.add ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2)))).congr
      (fun y _ => (h_integrand_eq y).symm)
  have h_nn : (0 : ℝ) ≤ ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg (|f u| - t * |g u|))
  have h_val : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
      A - 2 * t * B + t ^ 2 * C := by
    have hcongr : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
        ∫ y in (0 : ℝ)..L,
          (f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2)) :=
      intervalIntegral.integral_congr (fun y _ => h_integrand_eq y)
    rw [hcongr, intervalIntegral.integral_add hf_sq
      ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (-(2 * t))) (hg_sq.const_mul (t ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith
/-- Cauchy-Schwarz for interval integrals in square-root form. -/
theorem integral_abs_mul_le_sqrt
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    ∫ y in (0 : ℝ)..L, |f y * g y| ≤
      sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set B := ∫ y in (0 : ℝ)..L, |f y * g y|
  set R := sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
    sqrt (∫ y in (0 : ℝ)..L, g y ^ 2)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hR_nn : 0 ≤ R := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hsq := sq_integral_abs_mul_le hL hf_sq hg_sq hfg
  have hR_sq : R ^ 2 =
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
    simp only [R, mul_pow,
      sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _))]
  have : B ^ 2 ≤ R ^ 2 := by linarith
  exact le_of_sq_le_sq this hR_nn
/-- Agmon's inequality with only right derivatives on the open interval.

This is the version compatible with zero-extended interval-domain lifts: the
endpoints need not have full `HasDerivAt` data.  The proof is the same as
`agmon_inequality_interval`, using Mathlib's FTC variant for functions
continuous on the closed interval and right-differentiable on the interior. -/
theorem agmon_inequality_interval_rightDeriv
    {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 L))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) L, HasDerivWithinAt f (f' x) (Ioi x) x)
    (_hf'_int : IntervalIntegrable f' volume 0 L)
    (hf_sq_int : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hf'_sq_int : IntervalIntegrable (fun y => f' y ^ 2) volume 0 L)
    (hff'_int : IntervalIntegrable (fun y => f y * f' y) volume 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x ^ 2 ≤ (2 / L) * (∫ y in (0 : ℝ)..L, f y ^ 2) +
      2 * sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, f' y ^ 2) := by
  set If2 := ∫ y in (0 : ℝ)..L, f y ^ 2 with hIf2_def
  set If'2 := ∫ y in (0 : ℝ)..L, f' y ^ 2 with hIf'2_def
  have hIf2_nn : 0 ≤ If2 := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hfsq_deriv : ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivWithinAt (fun t => f t ^ 2) (2 * f s * f' s) (Ioi s) s := by
    intro s hs
    have h := HasDerivWithinAt.fun_pow (hf_deriv s hs) 2
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> (try rfl)
    ring
  have hfsq_cont : ContinuousOn (fun t => f t ^ 2) (Icc (0 : ℝ) L) := by
    have hmul : ContinuousOn (fun t => f t * f t) (Icc (0 : ℝ) L) :=
      hf_cont.mul hf_cont
    refine hmul.congr ?_
    intro t ht
    ring
  have h2ff'_int : IntervalIntegrable (fun s => 2 * f s * f' s) volume 0 L :=
    (hff'_int.const_mul 2).congr (fun s _ => by ring)
  have habs_ff' : IntervalIntegrable (fun y => |f y * f' y|) volume 0 L := by
    have := hff'_int.norm
    simp only [Real.norm_eq_abs] at this
    exact this
  have hftc : ∀ y₀ ∈ Icc (0 : ℝ) L,
      ∫ s in y₀..x, (2 * f s * f' s) = f x ^ 2 - f y₀ ^ 2 := by
    intro y₀ hy₀
    have hsub : uIcc y₀ x ⊆ Icc 0 L := uIcc_subset_Icc hy₀ hx
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hcont := hfsq_cont.mono hsub)
      (hderiv := by
        intro s hs
        have hs_uIoo : s ∈ uIoo y₀ x := by
          simpa [Ioo_min_max] using hs
        exact hfsq_deriv s (uIoo_subset_Ioo hy₀ hx hs_uIoo))
      (hint := h2ff'_int.mono
        (uIcc_subset_uIcc (Icc_subset_uIcc hy₀) (Icc_subset_uIcc hx))
        le_rfl)
  set Iff' := ∫ y in (0 : ℝ)..L, |f y * f' y|
  have hpointwise : ∀ y₀ ∈ Icc (0 : ℝ) L, f x ^ 2 ≤ f y₀ ^ 2 + 2 * Iff' := by
    intro y₀ hy₀
    have hftc_eq := hftc y₀ hy₀
    try simp only at hftc_eq
    have : f x ^ 2 = f y₀ ^ 2 + ∫ s in y₀..x, (2 * f s * f' s) := by
      linarith
    rw [this]
    suffices ∫ s in y₀..x, (2 * f s * f' s) ≤ 2 * Iff' by linarith
    calc ∫ s in y₀..x, (2 * f s * f' s)
        ≤ |∫ s in y₀..x, (2 * f s * f' s)| := le_abs_self _
      _ ≤ 2 * Iff' := by
        have habs_eq : (fun s => |2 * f s * f' s|) = fun s => 2 * |f s * f' s| := by
          funext s
          rw [show (2 : ℝ) * f s * f' s = 2 * (f s * f' s) from by ring,
            abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        have h_full_eq : ∫ s in (0 : ℝ)..L, |2 * f s * f' s| = 2 * Iff' := by
          simp_rw [habs_eq]
          exact intervalIntegral.integral_const_mul 2 _
        have h_abs_int : IntervalIntegrable (fun s => |2 * f s * f' s|) volume 0 L := by
          simp_rw [habs_eq]
          exact habs_ff'.const_mul 2
        rcases le_or_gt y₀ x with hle | hgt
        · calc |∫ s in y₀..x, (2 * f s * f' s)|
              ≤ ∫ s in y₀..x, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hy₀.1 hle hx.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc |∫ s in x..y₀, (2 * f s * f' s)|
              ≤ ∫ s in x..y₀, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hgt.le
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hx.1 hgt.le hy₀.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
  have havg : L * f x ^ 2 ≤ If2 + L * (2 * Iff') := by
    have hint_le : ∫ _ in (0 : ℝ)..L, f x ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (f y ^ 2 + 2 * Iff') :=
      intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hf_sq_int.add intervalIntegrable_const) (fun y hy => hpointwise y hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    rw [intervalIntegral.integral_add hf_sq_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    linarith
  have hcs : Iff' ≤ sqrt If2 * sqrt If'2 :=
    integral_abs_mul_le_sqrt hL hf_sq_int hf'_sq_int habs_ff'
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith [hcs]
end Chemotaxis.GagliardoNirenberg
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLemma41
/-- Quadratic absorption: if `a ≤ b √a + c` with `a, b, c ≥ 0`,
then `a ≤ b² + 2c`.

Proof: Young gives `b √a ≤ b²/2 + a/2`, so `a ≤ b²/2 + a/2 + c`,
hence `a/2 ≤ b²/2 + c`. -/
theorem quadratic_absorption {a b c : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (h : a ≤ b * Real.sqrt a + c) :
    a ≤ b ^ 2 + 2 * c := by
  -- Young: b √a ≤ b²/2 + a/2   (from (b - √a)² ≥ 0)
  have hyoung : b * Real.sqrt a ≤ b ^ 2 / 2 + a / 2 := by
    have := sq_nonneg (b - Real.sqrt a)
    rw [sub_sq, Real.sq_sqrt ha] at this
    nlinarith
  linarith
/-- Full interpolation absorption: if
  `Y ≤ 2δY + δp√(YG) + C Mᵖ`
with `0 < δ < 1/4`, `Y, G, Mᵖ ≥ 0`, `p > 0`, `C ≥ 0`,
then
  `Y ≤ (δ²p²/(1-2δ)²) G + (2C/(1-2δ)) Mᵖ`.

This combines rearrangement with `quadratic_absorption`. -/
theorem interpolation_absorption {Y G Mp δ pv C : ℝ}
    (hY : 0 ≤ Y) (hG : 0 ≤ G) (hMp : 0 ≤ Mp)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4) (hp : 0 < pv)
    (hC : 0 ≤ C)
    (hineq : Y ≤ 2 * δ * Y + δ * pv * Real.sqrt (Y * G) + C * Mp) :
    Y ≤ δ ^ 2 * pv ^ 2 / (1 - 2 * δ) ^ 2 * G +
      2 * C / (1 - 2 * δ) * Mp := by
  have h1_2δ : 0 < 1 - 2 * δ := by linarith
  -- Rearrange: (1 - 2δ) Y ≤ δp √(YG) + C Mp
  have h1 : (1 - 2 * δ) * Y ≤ δ * pv * Real.sqrt (Y * G) + C * Mp := by
    linarith
  -- Divide by (1 - 2δ): Y ≤ δp/(1-2δ) √(YG) + C/(1-2δ) Mp
  have h2 : Y ≤ δ * pv / (1 - 2 * δ) * Real.sqrt (Y * G) +
      C / (1 - 2 * δ) * Mp := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, le_div_iff₀ h1_2δ]
    linarith
  -- Factor √(YG) = √Y · √G
  rw [Real.sqrt_mul hY] at h2
  -- Rearrange into the form: Y ≤ B · √Y + C'
  have h3 : Y ≤ (δ * pv / (1 - 2 * δ) * Real.sqrt G) * Real.sqrt Y +
      C / (1 - 2 * δ) * Mp := by
    linarith [mul_assoc (δ * pv / (1 - 2 * δ)) (Real.sqrt G) (Real.sqrt Y),
      mul_comm (Real.sqrt G) (Real.sqrt Y)]
  -- Apply quadratic absorption: Y ≤ B² + 2C'
  have h4 := quadratic_absorption hY
    (mul_nonneg (div_nonneg (mul_nonneg hδ_pos.le hp.le) h1_2δ.le)
      (Real.sqrt_nonneg G))
    (mul_nonneg (div_nonneg hC h1_2δ.le) hMp) h3
  -- Simplify B² = δ²p²/(1-2δ)² · G
  have h5 : (δ * pv / (1 - 2 * δ) * Real.sqrt G) ^ 2 =
      δ ^ 2 * pv ^ 2 / (1 - 2 * δ) ^ 2 * G := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hG]
  have h6 : 2 * (C / (1 - 2 * δ) * Mp) = 2 * C / (1 - 2 * δ) * Mp := by ring
  linarith
end Chemotaxis.Paper2.IntervalDomainLemma41
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Strict positivity of the zero-extension on the closed physical interval. -/
theorem intervalDomainLift_pos_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift f y := by
  intro y hy
  simpa [intervalDomainLift, hy] using hf_pos ⟨y, hy⟩
/-- Nonvanishing form of `intervalDomainLift_pos_on_Icc`, for real-power APIs. -/
theorem intervalDomainLift_ne_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift f y ≠ 0 := by
  intro y hy
  exact ne_of_gt (intervalDomainLift_pos_on_Icc hf_pos y hy)
/-- Closed-interval continuity of positive real powers of a C² interval-domain lift. -/
theorem intervalDomainLift_rpow_continuousOn_Icc
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun y => (intervalDomainLift f y) ^ (q / 2)) (Set.Icc (0 : ℝ) 1) :=
  hfC2.continuousOn.rpow_const
    (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
/-- Interior right-derivative chain rule for `g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_hasDerivWithinAt_Ioi
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (fun z => (intervalDomainLift f z) ^ (q / 2))
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y)
        (Set.Ioi y) y := by
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  have hdiffOn :
      DifferentiableOn ℝ (intervalDomainLift f) (Set.Ioo (0 : ℝ) 1) :=
    (hfC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self
  have hdiffAt : DifferentiableAt ℝ (intervalDomainLift f) y :=
    hdiffOn.differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hbase :
      HasDerivAt (intervalDomainLift f) (deriv (intervalDomainLift f) y) y :=
    hdiffAt.hasDerivAt
  have hpow := hbase.rpow_const (p := q / 2)
    (Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hyIcc))
  have hwithin := hpow.hasDerivWithinAt (s := Set.Ioi y)
  convert hwithin using 1 <;> (try rfl)
  ring
/-- Real-power half exponent squares back to the original exponent. -/
theorem rpow_half_sq_of_nonneg {a q : ℝ} (ha : 0 ≤ a) :
    (a ^ (q / 2)) ^ 2 = a ^ q := by
  rw [← Real.rpow_mul_natCast ha (q / 2) 2]
  ring_nf
/-- Squared chain-rule factor for `d(a^(q/2))`. -/
theorem rpow_half_deriv_sq_factor {a b q : ℝ} (ha : 0 ≤ a) :
    ((q / 2) * a ^ (q / 2 - 1) * b) ^ 2 =
      (q ^ 2 / 4) * (a ^ (q - 2) * b ^ 2) := by
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast ha (q / 2 - 1) 2]
  ring_nf
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
/-- The `g²` integral for `g = (intervalDomainLift f)^(q/2)` is the subtype
`f^q` integral. -/
theorem intervalDomainLift_rpow_half_sq_integral_eq
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    (∫ y in (0 : ℝ)..1, ((intervalDomainLift f y) ^ (q / 2)) ^ 2) =
      intervalDomain.integral (fun x => f x ^ q) := by
  rw [intervalDomain_integral_rpow_eq_lift_integral (q := q) (f := f)]
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  exact rpow_half_sq_of_nonneg (intervalDomainLift_pos_on_Icc hf_pos y hyIcc).le
/-- Integrability of the `g²` term for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_half_sq_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y => ((intervalDomainLift f y) ^ (q / 2)) ^ 2) volume (0 : ℝ) 1 :=
  (((intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2).pow 2).mono
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
/-- Integrability of the `g'²` term for
`g = (intervalDomainLift f)^(q/2)`, using the ordinary derivative representative
on the open interval. -/
theorem intervalDomainLift_rpow_deriv_sq_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2)
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      deriv (intervalDomainLift f) y) ^ 2
  set rep : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y) ^ 2
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact (((continuousOn_const.mul hpow).mul hdw).pow 2)
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
        deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- Integrability of the derivative representative for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_deriv_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y)
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      deriv (intervalDomainLift f) y
  set rep : ℝ → ℝ := fun y =>
    (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact (continuousOn_const.mul hpow).mul hdw
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
        deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- The `g'²` integral for `g = (intervalDomainLift f)^(q/2)` is the expected
constant multiple of the interval-domain gradient integral. -/
theorem intervalDomainLift_rpow_deriv_sq_integral_eq
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    (∫ y in (0 : ℝ)..1,
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2) =
      (q ^ 2 / 4) * intervalDomain.integral
        (fun x => f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) := by
  change (∫ y in (0 : ℝ)..1,
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2) =
      (q ^ 2 / 4) *
        (∫ y in (0 : ℝ)..1,
          intervalDomainLift
            (fun x : intervalDomain.Point =>
              f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  have hchain := rpow_half_deriv_sq_factor
    (a := intervalDomainLift f y) (b := deriv (intervalDomainLift f) y) (q := q)
    (intervalDomainLift_pos_on_Icc hf_pos y hyIcc).le
  have hlift :
      intervalDomainLift
          (fun x : intervalDomain.Point =>
            f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y =
        (intervalDomainLift f y) ^ (q - 2) *
          (deriv (intervalDomainLift f) y) ^ 2 := by
    simp [intervalDomainLift, intervalDomain, intervalDomainGradNorm, hyIcc, sq_abs]
  change ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y) ^ 2 =
      (q ^ 2 / 4) *
        intervalDomainLift
          (fun x : intervalDomain.Point =>
            f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y
  rw [hchain, hlift]
/-- Integrability of the `g * g'` term for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_deriv_product_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        (intervalDomainLift f y) ^ (q / 2) *
          ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
            deriv (intervalDomainLift f) y))
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    (intervalDomainLift f y) ^ (q / 2) *
      ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y)
  set rep : ℝ → ℝ := fun y =>
    (intervalDomainLift f y) ^ (q / 2) *
      ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y)
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow0 : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2)) (Set.Icc (0 : ℝ) 1) :=
      intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2
    have hpow1 : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact hpow0.mul ((continuousOn_const.mul hpow1).mul hdw)
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
      deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- Endpoint-safe Agmon applied to `g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_agmon_bound
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (intervalDomainLift f x) ^ q ≤
      2 * intervalDomain.integral (fun z => f z ^ q) +
        2 * Real.sqrt (intervalDomain.integral (fun z => f z ^ q)) *
          Real.sqrt
            ((q ^ 2 / 4) *
              intervalDomain.integral
                (fun z => f z ^ (q - 2) *
                  (intervalDomain.gradNorm f z) ^ 2)) := by
  have hag := Chemotaxis.GagliardoNirenberg.agmon_inequality_interval_rightDeriv
    (L := 1) (by norm_num : (0 : ℝ) < 1)
    (f := fun y => (intervalDomainLift f y) ^ (q / 2))
    (f' := fun y =>
      (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y)
    (intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_hasDerivWithinAt_Ioi (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_half_sq_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_sq_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_product_intervalIntegrable (q := q) hf_pos hfC2)
    hx
  have hxpow :
      ((intervalDomainLift f x) ^ (q / 2)) ^ 2 =
        (intervalDomainLift f x) ^ q :=
    rpow_half_sq_of_nonneg (intervalDomainLift_pos_on_Icc hf_pos x hx).le
  rw [hxpow,
    intervalDomainLift_rpow_half_sq_integral_eq (q := q) hf_pos,
    intervalDomainLift_rpow_deriv_sq_integral_eq (q := q) hf_pos] at hag
  norm_num at hag
  simpa [mul_assoc] using hag
/-- Nonnegativity of interval-domain positive real-power integrals. -/
theorem intervalDomain_integral_rpow_nonneg
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    0 ≤ intervalDomain.integral (fun x => f x ^ q) := by
  change 0 ≤ ∫ y in (0 : ℝ)..1,
    intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  simp [intervalDomainLift, hy, Real.rpow_nonneg (hf_pos ⟨y, hy⟩).le q]
/-- Nonnegativity of the weighted gradient integral appearing in the Agmon
interpolation estimate. -/
theorem intervalDomain_integral_weighted_grad_nonneg
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    0 ≤ intervalDomain.integral
      (fun x => f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) := by
  change 0 ≤ ∫ y in (0 : ℝ)..1,
    intervalDomainLift
      (fun x : intervalDomain.Point =>
        f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hnn :
      0 ≤ f ⟨y, hy⟩ ^ (q - 2) * (deriv (intervalDomainLift f) y) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (hf_pos ⟨y, hy⟩).le _) (sq_nonneg _)
  simpa [intervalDomainLift, intervalDomain, intervalDomainGradNorm, hy, sq_abs] using hnn
/-- A positive C² interval-domain slice has strictly positive mass. -/
theorem intervalDomain_integral_pos
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    0 < intervalDomain.integral f := by
  change 0 < ∫ y in (0 : ℝ)..1, intervalDomainLift f y
  refine intervalIntegral.integral_pos (by norm_num) hfC2.continuousOn ?_ ?_
  · intro y hy
    exact (intervalDomainLift_pos_on_Icc hf_pos y ⟨le_of_lt hy.1, hy.2⟩).le
  · refine ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact intervalDomainLift_pos_on_Icc hf_pos ((1 : ℝ) / 2)
      ⟨by norm_num, by norm_num⟩
/-- The Agmon square-root term after the chain-rule rewrite is
`q * sqrt (Y * G)` for positive `q`. -/
theorem agmon_sqrt_term_eq
    {q Y G : ℝ} (hq : 0 ≤ q) (hY : 0 ≤ Y) :
    2 * Real.sqrt Y * Real.sqrt ((q ^ 2 / 4) * G) =
      q * Real.sqrt (Y * G) := by
  have hqhalf : 0 ≤ q / 2 := div_nonneg hq (by norm_num)
  have hcoef : q ^ 2 / 4 = (q / 2) ^ 2 := by ring
  calc
    2 * Real.sqrt Y * Real.sqrt ((q ^ 2 / 4) * G)
        = 2 * Real.sqrt Y * Real.sqrt (((q / 2) ^ 2) * G) := by
          rw [hcoef]
    _ = 2 * Real.sqrt Y * ((q / 2) * Real.sqrt G) := by
          rw [Real.sqrt_mul (sq_nonneg (q / 2)) G, Real.sqrt_sq hqhalf]
    _ = q * (Real.sqrt Y * Real.sqrt G) := by ring
    _ = q * Real.sqrt (Y * G) := by
          rw [Real.sqrt_mul hY G]
/-- Endpoint-safe Agmon with the derivative integral simplified to
`q * sqrt (Y * G)` under `1 < q`. -/
theorem intervalDomainLift_rpow_agmon_bound_qsqrt
    {q : ℝ} (hq : 1 < q) {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (intervalDomainLift f x) ^ q ≤
      2 * intervalDomain.integral (fun z => f z ^ q) +
        q * Real.sqrt
          (intervalDomain.integral (fun z => f z ^ q) *
            intervalDomain.integral
              (fun z => f z ^ (q - 2) *
                (intervalDomain.gradNorm f z) ^ 2)) := by
  set Y : ℝ := intervalDomain.integral (fun z => f z ^ q)
  set G : ℝ := intervalDomain.integral
    (fun z => f z ^ (q - 2) * (intervalDomain.gradNorm f z) ^ 2)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact intervalDomain_integral_rpow_nonneg (q := q) hf_pos
  have hbase := intervalDomainLift_rpow_agmon_bound (q := q) hf_pos hfC2 hx
  have hsqrt :
      2 * Real.sqrt Y * Real.sqrt ((q ^ 2 / 4) * G) =
        q * Real.sqrt (Y * G) :=
    agmon_sqrt_term_eq (le_of_lt (lt_trans zero_lt_one hq)) hY
  simpa [Y, G, hsqrt] using hbase
/-- Scalar Young absorption for real powers, localized here to keep the uniform
Agmon bridge independent of the higher-level a-priori files. -/
theorem scalar_rpow_young_absorb
    {r s A eps x : ℝ} (hr : 0 < r) (hrs : r < s)
    (hA : 0 ≤ A) (heps : 0 < eps) (hx : 0 ≤ x) :
    A * x ^ r ≤ eps * x ^ s +
      ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
        (s / (s - r)) := by
  let pExp : ℝ := s / r
  let qExp : ℝ := s / (s - r)
  have hp_gt : 1 < pExp := by
    dsimp [pExp]
    rw [one_lt_div hr]
    exact hrs
  have hq_gt : 1 < qExp := by
    dsimp [qExp]
    have hsr : 0 < s - r := sub_pos.mpr hrs
    rw [one_lt_div hsr]
    linarith
  have hp_pos : 0 < pExp := lt_trans zero_lt_one hp_gt
  have hp_ne : pExp ≠ 0 := ne_of_gt hp_pos
  have hpq : pExp.HolderConjugate qExp := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [pExp, qExp]
    field_simp [ne_of_gt hr, ne_of_gt (sub_pos.mpr hrs),
      ne_of_gt (lt_trans hr hrs)]
    ring
  let B : ℝ := (eps * pExp) ^ (1 / pExp)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact Real.rpow_pos_of_pos (mul_pos heps hp_pos) _
  have hleft_nonneg : 0 ≤ B * x ^ r :=
    mul_nonneg hB_pos.le (Real.rpow_nonneg hx _)
  have hright_nonneg : 0 ≤ A / B := div_nonneg hA hB_pos.le
  have hY := Real.young_inequality_of_nonneg
    (a := B * x ^ r) (b := A / B) hleft_nonneg hright_nonneg hpq
  have hab : (B * x ^ r) * (A / B) = A * x ^ r := by
    field_simp [ne_of_gt hB_pos]
  have hBp : B ^ pExp = eps * pExp := by
    dsimp [B]
    rw [← Real.rpow_mul (mul_pos heps hp_pos).le]
    have : (1 / pExp) * pExp = 1 := by field_simp [hp_ne]
    rw [this, Real.rpow_one]
  have hxrp : (x ^ r) ^ pExp = x ^ s := by
    rw [← Real.rpow_mul hx]
    dsimp [pExp]
    have : r * (s / r) = s := by field_simp [ne_of_gt hr]
    rw [this]
  have hterm1 : (B * x ^ r) ^ pExp / pExp = eps * x ^ s := by
    rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hx _), hBp, hxrp]
    field_simp [ne_of_gt hp_pos]
  calc
    A * x ^ r = (B * x ^ r) * (A / B) := hab.symm
    _ ≤ (B * x ^ r) ^ pExp / pExp + (A / B) ^ qExp / qExp := hY
    _ = eps * x ^ s + (A / B) ^ qExp / qExp := by rw [hterm1]
    _ = eps * x ^ s +
        ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
          (s / (s - r)) := by
      congr 1
      dsimp [B, pExp, qExp]
      congr 2
      rw [show 1 / (s / r) = r / s by
        field_simp [ne_of_gt hr, ne_of_gt (lt_trans hr hrs)]]
/-- Young in the exact mass/supremum form used after Agmon:
`M S^((q-1)/q) ≤ δ S + C(q,δ) M^q`. -/
theorem young_mass_agmon_absorb
    {q δ M S : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hS : 0 ≤ S) :
    M * S ^ ((q - 1) / q) ≤ δ * S +
      (((1 / ((δ * (q / (q - 1))) ^ ((q - 1) / q))) ^ q) / q) *
        M ^ q := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hr_pos : 0 < (q - 1) / q := div_pos hqm1_pos hq_pos
  have hr_lt_one : (q - 1) / q < 1 := by
    rw [div_lt_one hq_pos]
    linarith
  have hy := scalar_rpow_young_absorb
    (r := (q - 1) / q) (s := 1) (A := M) (eps := δ) (x := S)
    hr_pos hr_lt_one hM hδ hS
  have hsr : 1 - (q - 1) / q = 1 / q := by
    field_simp [hq_ne]
    ring
  have hconj : 1 / (1 - (q - 1) / q) = q := by
    rw [hsr]
    field_simp [hq_ne]
  have hp : 1 / ((q - 1) / q) = q / (q - 1) := by
    field_simp [hq_ne, ne_of_gt hqm1_pos]
  set D : ℝ := (δ * (q / (q - 1))) ^ ((q - 1) / q) with hD
  have hD_pos : 0 < D := by
    dsimp [D]
    exact Real.rpow_pos_of_pos
      (mul_pos hδ (div_pos hq_pos hqm1_pos)) _
  have hconst :
      ((M / D) ^ q) / q =
        (((1 / D) ^ q) / q) * M ^ q := by
    rw [div_eq_mul_inv M D,
      Real.mul_rpow hM (inv_nonneg.mpr hD_pos.le)]
    field_simp [ne_of_gt hq_pos]
  calc
    M * S ^ ((q - 1) / q)
        ≤ δ * S +
          ((M / (δ * (q / (q - 1))) ^ ((q - 1) / q)) ^ q) / q := by
          simpa [Real.rpow_one, hconj, hp, div_one] using hy
    _ = δ * S + (((1 / D) ^ q) / q) * M ^ q := by
          rw [hD, hconst]
/-- Convert a pointwise Agmon bound on `f^q` into the mass-supremum
interpolation precursor `∫ f^q ≤ S^((q-1)/q) ∫ f`. -/
theorem intervalDomain_integral_rpow_le_mass_agmon_rpow
    {q S : ℝ} {f : intervalDomain.Point → ℝ}
    (hq : 1 < q)
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hpoint : ∀ y ∈ Set.Icc (0 : ℝ) 1, (intervalDomainLift f y) ^ q ≤ S) :
    intervalDomain.integral (fun x => f x ^ q) ≤
      S ^ ((q - 1) / q) * intervalDomain.integral f := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hr_nonneg : 0 ≤ (q - 1) / q :=
    (div_pos (sub_pos.mpr hq) hq_pos).le
  have hleft_cont :
      ContinuousOn (fun y => (intervalDomainLift f y) ^ q) (Set.Icc (0 : ℝ) 1) :=
    hfC2.continuousOn.rpow_const
      (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
  have hleft_int :
      IntervalIntegrable (fun y => (intervalDomainLift f y) ^ q) volume (0 : ℝ) 1 :=
    (hleft_cont.mono
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hright_int :
      IntervalIntegrable
        (fun y => S ^ ((q - 1) / q) * intervalDomainLift f y)
        volume (0 : ℝ) 1 := by
    have hright_cont : ContinuousOn
        (fun y => S ^ ((q - 1) / q) * intervalDomainLift f y)
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact continuousOn_const.mul hfC2.continuousOn
    exact hright_cont.intervalIntegrable
  have hpt :
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (intervalDomainLift f y) ^ q ≤
          S ^ ((q - 1) / q) * intervalDomainLift f y := by
    intro y hy
    have hpos := intervalDomainLift_pos_on_Icc hf_pos y hy
    have hmono :
        ((intervalDomainLift f y) ^ q) ^ ((q - 1) / q) ≤
          S ^ ((q - 1) / q) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hpos.le q) (hpoint y hy) hr_nonneg
    have hpowr :
        (intervalDomainLift f y) ^ (q - 1) =
          ((intervalDomainLift f y) ^ q) ^ ((q - 1) / q) := by
      have hmul : q * ((q - 1) / q) = q - 1 := by
        field_simp [hq_ne]
      calc
        (intervalDomainLift f y) ^ (q - 1)
            = (intervalDomainLift f y) ^ (q * ((q - 1) / q)) := by rw [hmul]
        _ = ((intervalDomainLift f y) ^ q) ^ ((q - 1) / q) := by
              rw [Real.rpow_mul hpos.le]
    have hsplit :
        (intervalDomainLift f y) ^ q =
          intervalDomainLift f y * (intervalDomainLift f y) ^ (q - 1) := by
      calc
        (intervalDomainLift f y) ^ q
            = (intervalDomainLift f y) ^ ((1 : ℝ) + (q - 1)) := by ring_nf
        _ = (intervalDomainLift f y) ^ (1 : ℝ) *
              (intervalDomainLift f y) ^ (q - 1) := by
              exact Real.rpow_add hpos (1 : ℝ) (q - 1)
        _ = intervalDomainLift f y * (intervalDomainLift f y) ^ (q - 1) := by
              rw [Real.rpow_one]
    calc
      (intervalDomainLift f y) ^ q
          = intervalDomainLift f y * (intervalDomainLift f y) ^ (q - 1) := hsplit
      _ = intervalDomainLift f y *
            ((intervalDomainLift f y) ^ q) ^ ((q - 1) / q) := by rw [hpowr]
      _ ≤ intervalDomainLift f y * S ^ ((q - 1) / q) :=
            mul_le_mul_of_nonneg_left hmono hpos.le
      _ = S ^ ((q - 1) / q) * intervalDomainLift f y := by ring
  rw [intervalDomain_integral_rpow_eq_lift_integral (q := q) (f := f)]
  calc
    (∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q)
        ≤ ∫ y in (0 : ℝ)..1,
            S ^ ((q - 1) / q) * intervalDomainLift f y :=
          intervalIntegral.integral_mono_on
            (by norm_num : (0 : ℝ) ≤ 1) hleft_int hright_int hpt
    _ = S ^ ((q - 1) / q) * intervalDomain.integral f := by
          change (∫ y in (0 : ℝ)..1,
              S ^ ((q - 1) / q) * intervalDomainLift f y) =
            S ^ ((q - 1) / q) * (∫ y in (0 : ℝ)..1, intervalDomainLift f y)
          rw [intervalIntegral.integral_const_mul]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation

theorem solution :
    UnitIntervalPositiveAgmonInterpolation := by
  intro q hq eps heps
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_sq_pos : 0 < q ^ 2 := sq_pos_of_ne_zero (ne_of_gt hq_pos)
  let δ : ℝ := min (1 / 8) (eps / (8 * q ^ 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num)
      (div_pos heps (mul_pos (by norm_num) hq_sq_pos))
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hδ_le_eighth : δ ≤ 1 / 8 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_lt_quarter : δ < 1 / 4 := by
    linarith
  have hδ_le_eps_q : δ ≤ eps / (8 * q ^ 2) := by
    dsimp [δ]
    exact min_le_right _ _
  have hden_pos : 0 < 1 - 2 * δ := by
    linarith
  have hcoeff_le :
      δ ^ 2 * q ^ 2 / (1 - 2 * δ) ^ 2 ≤ eps := by
    have hδq : δ * q ^ 2 ≤ eps / 8 := by
      have hmul := mul_le_mul_of_nonneg_right hδ_le_eps_q (sq_nonneg q)
      have hcancel : eps / (8 * q ^ 2) * q ^ 2 = eps / 8 := by
        field_simp [ne_of_gt hq_sq_pos]
      simpa [hcancel] using hmul
    have hδ2q : δ ^ 2 * q ^ 2 ≤ eps / 64 := by
      nlinarith [hδq, hδ_le_eighth, hδ_nonneg, heps]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - 2 * δ := by
      nlinarith
    have hden_sq_ge : (1 / 4 : ℝ) ≤ (1 - 2 * δ) ^ 2 := by
      nlinarith [sq_nonneg ((1 - 2 * δ) - (1 / 2 : ℝ))]
    have hmain : δ ^ 2 * q ^ 2 ≤ eps * (1 - 2 * δ) ^ 2 := by
      nlinarith
    rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
    exact hmain
  let Cyoung : ℝ :=
    ((1 / ((δ * (q / (q - 1))) ^ ((q - 1) / q))) ^ q) / q
  let Ceps : ℝ := max 1 (2 * Cyoung / (1 - 2 * δ))
  have hCeps_pos : 0 < Ceps := by
    dsimp [Ceps]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Ceps, hCeps_pos, ?_⟩
  intro f hf_pos hfC2
  set Y : ℝ := intervalDomain.integral (fun x => f x ^ q) with hY_def
  set G : ℝ := intervalDomain.integral
    (fun x => f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) with hG_def
  set M : ℝ := intervalDomain.integral f with hM_def
  set S : ℝ := 2 * Y + q * Real.sqrt (Y * G) with hS_def
  have hY_nonneg : 0 ≤ Y := by
    rw [hY_def]
    exact intervalDomain_integral_rpow_nonneg (q := q) hf_pos
  have hG_nonneg : 0 ≤ G := by
    rw [hG_def]
    exact intervalDomain_integral_weighted_grad_nonneg (q := q) hf_pos
  have hM_pos : 0 < M := by
    rw [hM_def]
    exact intervalDomain_integral_pos hf_pos hfC2
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hMp_nonneg : 0 ≤ M ^ q := Real.rpow_nonneg hM_nonneg q
  have hS_nonneg : 0 ≤ S := by
    rw [hS_def]
    have hYG : 0 ≤ Y * G := mul_nonneg hY_nonneg hG_nonneg
    nlinarith [Real.sqrt_nonneg (Y * G), hq_pos]
  have hpoint :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, (intervalDomainLift f y) ^ q ≤ S := by
    intro y hy
    rw [hS_def, hY_def, hG_def]
    exact intervalDomainLift_rpow_agmon_bound_qsqrt hq hf_pos hfC2 hy
  have hmass_sup :
      Y ≤ S ^ ((q - 1) / q) * M := by
    rw [hY_def, hM_def]
    exact intervalDomain_integral_rpow_le_mass_agmon_rpow
      hq hf_pos hfC2 hpoint
  have hCyoung_nonneg : 0 ≤ Cyoung := by
    dsimp [Cyoung]
    exact div_nonneg
      (Real.rpow_nonneg
        (div_nonneg zero_le_one
          (Real.rpow_nonneg
            (mul_nonneg hδ_nonneg (div_nonneg hq_pos.le (sub_pos.mpr hq).le)) _))
        q)
      hq_pos.le
  have hyoung :
      M * S ^ ((q - 1) / q) ≤ δ * S + Cyoung * M ^ q := by
    dsimp [Cyoung]
    exact young_mass_agmon_absorb hq hδ_pos hM_nonneg hS_nonneg
  have hpre : Y ≤ δ * S + Cyoung * M ^ q := by
    calc
      Y ≤ S ^ ((q - 1) / q) * M := hmass_sup
      _ = M * S ^ ((q - 1) / q) := by ring
      _ ≤ δ * S + Cyoung * M ^ q := hyoung
  have hineq :
      Y ≤ 2 * δ * Y + δ * q * Real.sqrt (Y * G) + Cyoung * M ^ q := by
    rw [hS_def] at hpre
    nlinarith
  have habs := Chemotaxis.Paper2.IntervalDomainLemma41.interpolation_absorption
    (Y := Y) (G := G) (Mp := M ^ q) (δ := δ) (pv := q) (C := Cyoung)
    hY_nonneg hG_nonneg hMp_nonneg hδ_pos hδ_lt_quarter hq_pos
    hCyoung_nonneg hineq
  have hCabs_le : 2 * Cyoung / (1 - 2 * δ) ≤ Ceps := by
    dsimp [Ceps]
    exact le_max_right _ _
  have hfinal :
      Y ≤ eps * G + Ceps * M ^ q := by
    calc
      Y ≤ δ ^ 2 * q ^ 2 / (1 - 2 * δ) ^ 2 * G +
            2 * Cyoung / (1 - 2 * δ) * M ^ q := habs
      _ ≤ eps * G + Ceps * M ^ q := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hcoeff_le hG_nonneg)
              (mul_le_mul_of_nonneg_right hCabs_le hMp_nonneg)
  simpa [Y, G, M] using hfinal
