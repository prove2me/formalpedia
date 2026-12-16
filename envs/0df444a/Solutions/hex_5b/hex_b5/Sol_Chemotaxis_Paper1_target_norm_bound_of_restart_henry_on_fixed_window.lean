-- Prove2me | solution 1 for Chemotaxis.Paper1.target_norm_bound_of_restart_henry_on_fixed_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:54.709919+00:00
-- url     : https://prove2.me/submissions/310d2a95-859f-4178-a52f-5b8ae1f46846

import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup
import Theorems.hex_27.hex_63.Thm_Chemotaxis_Paper1_volterra_const_invSqrt_profile_bound_of_bddAbove

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Translate an interval integral on `[a, a + q]` to restart-time
coordinates on `[0, q]`. -/
theorem intervalIntegral_restart_eq
    (a q : ℝ) (f : ℝ → ℝ) :
    (∫ s in a..a + q, f s) = ∫ τ in (0 : ℝ)..q, f (a + τ) := by
  simp
/-- Restart-time change of variables for the constant-plus-inverse-square-root
Volterra kernel. -/
theorem intervalIntegral_restart_invSqrtKernel_eq
    (a q C0 C1 : ℝ) (x : ℝ → ℝ) :
    (∫ s in a..a + q,
        (C0 + C1 * (a + q - s) ^ (-1 / 2 : ℝ)) * x s) =
      ∫ τ in (0 : ℝ)..q,
        (C0 + C1 * (q - τ) ^ (-1 / 2 : ℝ)) * x (a + τ) := by
  rw [intervalIntegral_restart_eq]
  refine intervalIntegral.integral_congr (fun τ _ ↦ ?_)
  congr 3
  ring_nf
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The norm of an `L²` profile remains interval-integrable after translating
the absolute interval `[a, a + q]` to restart coordinates `[0, q]`. -/
theorem wholeLineRealL2_norm_restart_intervalIntegrable
    {P : ℝ → WholeLineRealL2} {a q : ℝ}
    (hP : IntervalIntegrable P volume a (a + q)) :
    IntervalIntegrable (fun τ : ℝ ↦ ‖P (a + τ)‖) volume 0 q := by
  have hshift := hP.norm.comp_add_right a
  simpa [add_comm] using hshift
/-- A bounded interval-integrable scalar profile can be multiplied by the
inverse-square-root heat-gradient kernel without losing interval
integrability. -/
theorem intervalIntegrable_invSqrt_sub_mul_of_abs_le
    {x : ℝ → ℝ} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hx : IntervalIntegrable x volume 0 r)
    (hbound : ∀ s ∈ Icc (0 : ℝ) r, |x s| ≤ K) :
    IntervalIntegrable
      (fun s : ℝ ↦ (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r := by
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ K * (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r :=
    intervalIntegrable_invSqrt_sub.const_mul K
  refine IntervalIntegrable.mono_fun' hdom
    (intervalIntegrable_invSqrt_sub.aestronglyMeasurable_restrict_uIoc.mul
      hx.aestronglyMeasurable_restrict_uIoc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hr.le] at hs
  have hsIcc : s ∈ Icc (0 : ℝ) r := ⟨hs.1.le, hs.2⟩
  have hbase : 0 ≤ r - s := sub_nonneg.mpr hs.2
  have hkernel : 0 ≤ (r - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hbase _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkernel]
  simpa [mul_comm] using
    mul_le_mul (hbound s hsIcc) le_rfl hkernel hK
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A uniform upper bound for a history gives the bounded-above scaled profile
needed by the Henry closure.  No continuity or measurability is used here. -/
theorem bddAbove_sqrt_mul_image_Ioc_of_uniform_upper_bound
    {H K : ℝ} {x : ℝ → ℝ}
    (hK : 0 ≤ K)
    (hx : ∀ r ∈ Set.Ioc (0 : ℝ) H, x r ≤ K) :
    BddAbove
      ((fun r : ℝ => Real.sqrt r * x r) '' Set.Ioc (0 : ℝ) H) := by
  refine ⟨Real.sqrt H * K, ?_⟩
  rintro z ⟨r, hr, rfl⟩
  calc
    Real.sqrt r * x r ≤ Real.sqrt r * K :=
      mul_le_mul_of_nonneg_left (hx r hr) (Real.sqrt_nonneg r)
    _ ≤ Real.sqrt H * K :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr.2) hK
/-- Fixed-step form of
`bddAbove_sqrt_mul_image_Ioc_of_uniform_upper_bound`: a quotient ceiling with
an explicit inverse-step loss is enough for the preliminary boundedness
premise.  The later Henry estimate may remove that loss. -/
theorem bddAbove_sqrt_mul_image_Ioc_of_fixed_step_bound
    {H K₀ K₁ δ : ℝ} {x : ℝ → ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hδ : δ ≠ 0)
    (hx : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ K₀ + |δ⁻¹| * K₁) :
    BddAbove
      ((fun r : ℝ => Real.sqrt r * x r) '' Set.Ioc (0 : ℝ) H) := by
  have hδabs : 0 ≤ |δ⁻¹| := (abs_pos.mpr (inv_ne_zero hδ)).le
  apply bddAbove_sqrt_mul_image_Ioc_of_uniform_upper_bound
    (add_nonneg hK₀ (mul_nonneg hδabs hK₁))
  intro r hr
  exact hx r hr
/-- Direct fixed-step wrapper: the crude inverse-step ceiling supplies the
bounded-above premise, while the conclusion is the step-independent Henry
bound determined by the Volterra coefficients. -/
theorem volterra_const_invSqrt_profile_bound_of_fixed_step_bound
    {H A0 A1 F C0 C1 K₀ K₁ δ : ℝ} {x : ℝ → ℝ}
    (hH : 0 < H)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hF : 0 ≤ F)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hδ : δ ≠ 0)
    (hx_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) H, 0 ≤ x r)
    (hx_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable x volume 0 r)
    (hconv_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r)
    (hineq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
        F * (C0 * r + 2 * C1 * Real.sqrt r) +
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hcrude : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ K₀ + |δ⁻¹| * K₁) :
    ∀ r ∈ Set.Ioc (0 : ℝ) H,
      Real.sqrt r * x r ≤
        (A0 + A1 * Real.sqrt H +
          F * (C0 * H ^ (3 / 2 : ℝ) + 2 * C1 * H)) /
        (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
  apply volterra_const_invSqrt_profile_bound_of_bddAbove hH hA0 hA1 hF
    hC0 hC1 hx_nonneg hx_int hconv_int hineq hsmall
  exact bddAbove_sqrt_mul_image_Ioc_of_fixed_step_bound hK₀ hK₁ hδ
    hcrude
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Fixed-window adapter for the PDE inequality
`x(t) <= A (1 + t^(-1/2)) + K*x`.  A crude fixed-step quotient ceiling is
used only to discharge boundedness of the scaled profile; the resulting
Henry bound is independent of that ceiling and of the difference step. -/
theorem volterra_one_add_invSqrt_profile_bound_of_fixed_step_bound
    {H A C0 C1 K₀ K₁ delta : ℝ} {x : ℝ → ℝ}
    (hH : 0 < H) (hA : 0 ≤ A)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hdelta : delta ≠ 0)
    (hx_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) H, 0 ≤ x r)
    (hx_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable x volume 0 r)
    (hconv_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r)
    (hineq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ A * (1 + r ^ (-(1 / 2 : ℝ))) +
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hcrude : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ K₀ + |delta⁻¹| * K₁) :
    ∀ r ∈ Set.Ioc (0 : ℝ) H,
      Real.sqrt r * x r ≤
        A * (1 + Real.sqrt H) /
          (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
  have hnative :=
    volterra_const_invSqrt_profile_bound_of_fixed_step_bound
      (H := H) (A0 := A) (A1 := A) (F := 0)
      (C0 := C0) (C1 := C1) (K₀ := K₀) (K₁ := K₁)
      (δ := delta) (x := x)
      hH hA hA (by norm_num) hC0 hC1 hK₀ hK₁ hdelta
      hx_nonneg hx_int hconv_int
      (fun r hr => by
        calc
          x r ≤ A * (1 + r ^ (-(1 / 2 : ℝ))) +
              ∫ s in (0 : ℝ)..r,
                (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s :=
            hineq r hr
          _ = A * r ^ (-(1 / 2 : ℝ)) + A +
              0 * (C0 * r + 2 * C1 * Real.sqrt r) +
                ∫ s in (0 : ℝ)..r,
                  (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s := by
            ring)
      hsmall hcrude
  intro r hr
  have hrbound := hnative r hr
  calc
    Real.sqrt r * x r ≤
        (A + A * Real.sqrt H + 0) /
          (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
      simpa only [zero_mul] using hrbound
    _ = A * (1 + Real.sqrt H) /
          (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
      congr 1
      ring
end Chemotaxis.Paper1
end
end

open MeasureTheory Real Set
open scoped Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {t H A0 A1 F D0 D1 C0 C1 X0 K0 K1 delta : ℝ}
    (ht : 0 < t)
    (hH : 0 < H) (hHt : H ≤ t / 2)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hF : 0 ≤ F)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hX0 : 0 ≤ X0) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hdelta : delta ≠ 0)
    (P : ℝ → WholeLineRealL2)
    (hPint : IntervalIntegrable P volume 0 t)
    (hPbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖P s‖ ≤ X0)
    (hXcrude : X0 ≤ K0 + |delta⁻¹| * K1)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hrestart : ∀ a r : ℝ, 0 < a → a < r → r ≤ t →
      ‖P r‖ ≤
        A0 * (r - a) ^ (-(1 / 2 : ℝ)) + A1 +
          F * (D0 * (r - a) + 2 * D1 * Real.sqrt (r - a)) +
          ∫ s in a..r,
            (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * ‖P s‖) :
    Real.sqrt H * ‖P t‖ ≤
      ((A0 + A1 + F * (D0 * H + 2 * D1 * Real.sqrt H)) *
        (1 + Real.sqrt H)) /
      (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by
  let a : ℝ := t - H
  let x : ℝ → ℝ := fun q => ‖P (a + q)‖
  let A : ℝ := A0 + A1 + F * (D0 * H + 2 * D1 * Real.sqrt H)
  have ha : 0 < a := by
    dsimp only [a]
    linarith
  have ha0 : 0 ≤ a := ha.le
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hx_nonneg : ∀ q ∈ Set.Ioc (0 : ℝ) H, 0 ≤ x q := by
    intro q _hq
    exact norm_nonneg _
  have hsegment : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable P volume a (a + q) := by
    intro q hq
    have hqH : q ≤ H := hq.2
    apply hPint.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hq.1.le),
      Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Icc ha0 (by
      dsimp only [a]
      linarith)
  have hx_int : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable x volume 0 q := by
    intro q hq
    simpa only [x, add_comm] using
      (wholeLineRealL2_norm_restart_intervalIntegrable (hsegment q hq))
  have hx_bound : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      ∀ s ∈ Set.Icc (0 : ℝ) q, |x s| ≤ X0 := by
    intro q hq s hs
    have hqH : q ≤ H := hq.2
    have hsH : s ≤ H := hs.2.trans hqH
    have hast : a + s ∈ Set.Icc (0 : ℝ) t := by
      constructor
      · exact ha0.trans (le_add_of_nonneg_right hs.1)
      · dsimp only [a]
        linarith
    simp only [x, abs_of_nonneg (norm_nonneg _)]
    exact hPbound (a + s) hast
  have hconv_int : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (q - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 q := by
    intro q hq
    exact intervalIntegrable_invSqrt_sub_mul_of_abs_le hq.1 hX0
      (hx_int q hq) (hx_bound q hq)
  have hineq : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      x q ≤ A * (1 + q ^ (-(1 / 2 : ℝ))) +
        ∫ s in (0 : ℝ)..q,
          (C0 + C1 * (q - s) ^ (-(1 / 2 : ℝ))) * x s := by
    intro q hq
    have hqH : q ≤ H := hq.2
    have har : a < a + q := lt_add_of_pos_right _ hq.1
    have hart : a + q ≤ t := by
      dsimp only [a]
      linarith
    have hraw := hrestart a (a + q) ha har hart
    have hqHsqrt : Real.sqrt q ≤ Real.sqrt H :=
      Real.sqrt_le_sqrt hqH
    have hforce :
        A0 * q ^ (-(1 / 2 : ℝ)) + A1 +
            F * (D0 * q + 2 * D1 * Real.sqrt q) ≤
          A * (1 + q ^ (-(1 / 2 : ℝ))) := by
      have hDq : D0 * q + 2 * D1 * Real.sqrt q ≤
          D0 * H + 2 * D1 * Real.sqrt H := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hqH hD0)
          (mul_le_mul_of_nonneg_left hqHsqrt
            (mul_nonneg (by norm_num) hD1))
      have hregular : A1 + F * (D0 * q + 2 * D1 * Real.sqrt q) ≤ A := by
        dsimp only [A]
        have hmul := mul_le_mul_of_nonneg_left hDq hF
        linarith
      have hA0A : A0 ≤ A := by
        have hextra : 0 ≤ A1 + F * (D0 * H + 2 * D1 * Real.sqrt H) :=
          add_nonneg hA1
            (mul_nonneg hF
              (add_nonneg (mul_nonneg hD0 hH.le)
                (mul_nonneg (mul_nonneg (by norm_num) hD1)
                  (Real.sqrt_nonneg _))))
        dsimp only [A]
        linarith
      have hrpow : 0 ≤ q ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg hq.1.le _
      have hsing := mul_le_mul_of_nonneg_right hA0A hrpow
      calc
        A0 * q ^ (-(1 / 2 : ℝ)) + A1 +
            F * (D0 * q + 2 * D1 * Real.sqrt q) ≤
          A * q ^ (-(1 / 2 : ℝ)) + A := by linarith
        _ = A * (1 + q ^ (-(1 / 2 : ℝ))) := by ring
    have hint := intervalIntegral_restart_invSqrtKernel_eq a q C0 C1
      (fun s => ‖P s‖)
    dsimp only [x]
    rw [show a + q - a = q by ring] at hraw
    have hint' :
        (∫ s in a..a + q,
          (C0 + C1 * (a + q - s) ^ (-(1 / 2 : ℝ))) * ‖P s‖) =
        ∫ s in (0 : ℝ)..q,
          (C0 + C1 * (q - s) ^ (-(1 / 2 : ℝ))) * ‖P (a + s)‖ := by
      simpa only [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using hint
    rw [hint'] at hraw
    linarith
  have hcrude : ∀ q ∈ Set.Ioc (0 : ℝ) H,
      x q ≤ K0 + |delta⁻¹| * K1 := by
    intro q hq
    have hqH : q ≤ H := hq.2
    have haq : a + q ∈ Set.Icc (0 : ℝ) t := by
      constructor
      · exact ha0.trans (le_add_of_nonneg_right hq.1.le)
      · dsimp only [a]
        linarith
    exact (hPbound (a + q) haq).trans hXcrude
  have hclosed := volterra_one_add_invSqrt_profile_bound_of_fixed_step_bound
    hH hA hC0 hC1 hK0 hK1 hdelta hx_nonneg hx_int hconv_int hineq
      hsmall hcrude H ⟨hH, le_rfl⟩
  simpa only [x, a, A, sub_add_cancel] using hclosed
