-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.global_agmon_absorbed_interpolation_of_seed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:48.84034+00:00
-- url     : https://prove2.me/submissions/6088dc75-decd-4e35-a7d6-0f1a0a426224

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Theorems.hex_c0.hex_38.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_scalar_seed_agmon_absorb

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
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMoserClosure
/-- The concrete interval-domain terminal estimate: pointwise control of
`|u|^p` at one positive exponent controls the interval-domain sup norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_power_control
    {v : intervalDomain.Point → ℝ} {pExp R : ℝ}
    (hp : 0 < pExp) (hR : 0 ≤ R)
    (hpoint : ∀ x : intervalDomain.Point, |v x| ^ pExp ≤ R ^ pExp) :
    intervalDomain.supNorm v ≤ R := by
  change intervalDomainSupNorm v ≤ R
  unfold intervalDomainSupNorm
  apply Real.sSup_le
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (Real.rpow_le_rpow_iff (abs_nonneg (v x)) hR hp).mp (hpoint x)
  · exact hR
end Chemotaxis.Paper2.IntervalDomainMoserClosure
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
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem intervalDomain_solution_lift_u_pos
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < intervalDomainLift (u t) y := by
  have hval :
      intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hval]
  exact hsol.u_pos_prime ht0 htT
theorem intervalDomain_lp_diffusion_test_deriv_eq
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm),
      lt_of_le_of_ne hy.2 hy1⟩
  have hu_has :
      HasDerivAt (intervalDomainLift (u t))
        (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y := by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hpos : 0 < u t (⟨y, hyIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simpa [intervalDomainLift, hyIcc] using hpos
  have hpow0 :=
    hu_has.rpow_const (p := pExp - 1) (Or.inl (ne_of_gt hu_pos))
  have hpow :
      HasDerivAt (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
        (deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have htest_eq :
      intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
        =ᶠ[𝓝 y]
      fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simp only [intervalDomainLift, intervalDomainLpDiffusionTest, dif_pos hzIcc,
      abs_of_pos hpos]
    calc
      u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) =
        u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^
            ((pExp - 2) + 1) := by
          rw [Real.rpow_add hpos]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 1) := by
          congr 1
          ring
  have htest_has := hpow.congr_of_eventuallyEq htest_eq
  have hderiv_test :
      deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
        deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) :=
    htest_has.deriv
  rw [hderiv_test]
  ring
theorem intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change 0 ≤ intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simp only [intervalDomainLift, dif_pos hy, intervalDomain, intervalDomainGradNorm]
  exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (sq_nonneg _)
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
/-- Powers of positive classical solution slices are interval-integrable on
the concrete unit interval. -/
theorem intervalDomain_u_rpow_intervalIntegrable_of_regularity
    {params : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ q))
      MeasureTheory.volume 0 1 := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hcont_power : ContinuousOn
      (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hCu.continuousOn.rpow_const
      (fun y hy => Or.inl (hne y hy))
  have hcont_lift : ContinuousOn
      (intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ q))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one] at hcont_power ⊢
    refine hcont_power.congr ?_
    intro y hy
    simp [intervalDomainLift, hy]
  exact hcont_lift.intervalIntegrable
/-- On positive solution slices, the diffusion test with exponent `p/2 + 1`
is exactly the Moser power `u^(p/2)`. -/
theorem intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2)) =
      intervalDomainLift
        (intervalDomainLpDiffusionTest (pExp / 2 + 1) u t) := by
  funext y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · let x : intervalDomain.Point := ⟨y, hy⟩
    have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
    have hpow :
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
          (u t x) ^ (pExp / 2) := by
      calc
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
            (u t x) ^ (pExp / 2 + 1 - 2) * (u t x) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (u t x) ^ ((pExp / 2 + 1 - 2) + 1) := by
              rw [Real.rpow_add hu_pos]
        _ = (u t x) ^ (pExp / 2) := by
              congr 1
              ring
    simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, x,
      abs_of_pos hu_pos, hpow]
  · simp [intervalDomainLift, hy]
/-- Pointwise chain rule for the Moser power on the interval lift. -/
theorem intervalDomain_moser_power_deriv_eq_of_regularity
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (intervalDomainLift
          (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2))) y =
      (pExp / 2) * (intervalDomainLift (u t) y) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) y := by
  have hfun :=
    intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
      (pExp := pExp) hsol ht0 htT
  rw [hfun]
  have htest :=
    intervalDomain_lp_diffusion_test_deriv_eq
      (pExp := pExp / 2 + 1) hsol ht0 htT hy
  rw [show pExp / 2 + 1 - 1 = pExp / 2 by ring,
    show pExp / 2 + 1 - 2 = pExp / 2 - 1 by ring] at htest
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htest
/-- Pointwise algebraic identity behind the Moser-gradient conversion. -/
theorem intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    (x : intervalDomain.Point) :
    (intervalDomain.gradNorm
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          (intervalDomain.gradNorm (u t) x) ^ 2) := by
  let y : ℝ := x.1
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := x.2
  have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
  have hderiv :=
    intervalDomain_moser_power_deriv_eq_of_regularity
      (pExp := pExp) hsol ht0 htT hy
  have hpow : ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
      (u t x) ^ (pExp - 2) := by
    calc
      ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
          (u t x) ^ (pExp / 2 - 1) *
            (u t x) ^ (pExp / 2 - 1) := by
            ring
      _ = (u t x) ^ ((pExp / 2 - 1) + (pExp / 2 - 1)) := by
            rw [Real.rpow_add hu_pos]
      _ = (u t x) ^ (pExp - 2) := by
            congr 1
            ring
  change
    |deriv
      (intervalDomainLift
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2))) x.1| ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x.1| ^ 2)
  rw [hderiv]
  have hlift : intervalDomainLift (u t) y = u t x :=
    intervalDomainLift_coe_apply (u t) x
  rw [hlift]
  calc
    |pExp / 2 * (u t x) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) x.1| ^ 2 =
        (pExp / 2) ^ 2 *
          (((u t x) ^ (pExp / 2 - 1)) ^ 2 *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [sq_abs, sq_abs (deriv (intervalDomainLift (u t)) x.1)]
          ring
    _ =
        (pExp / 2) ^ 2 *
          ((u t x) ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [hpow]
/-- Integrated Moser-gradient identity on positive classical solution slices. -/
theorem intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral
        (fun x =>
          (intervalDomain.gradNorm
            (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2) =
      (pExp / 2) ^ 2 *
        intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change intervalDomainIntegral _ = (pExp / 2) ^ 2 * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hpoint :=
    intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
      (pExp := pExp) hsol ht0 htT x
  simpa [intervalDomainLift, hy, x] using hpoint
/-- Positivity of the classical solution makes every interval-domain power
integral nonnegative. -/
theorem intervalDomain_integral_u_rpow_nonneg_of_regularity
    {params : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ intervalDomain.integral (fun x => (u t x) ^ q) := by
  change 0 ≤ intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simpa [intervalDomainLift, hy] using Real.rpow_nonneg hu_pos.le q
end Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.IntervalDomainExistence
/-- A classical interval-domain solution has bounded spatial slices on every
interior time, from closed-interval spatial continuity. -/
theorem intervalDomain_solution_slice_abs_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomain.Point => |u t x|)) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn (hcont.abs)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hMx := hM ⟨x.1, x.2, rfl⟩
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply (u t) x
  simpa [hlift] using hMx
end Chemotaxis.IntervalDomainExistence
end
end

section
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.Paper2.IntervalDomainMoserClosure
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
 lemma intervalDomainSupNorm_nonneg_local
    (f : intervalDomain.Point → ℝ) :
    0 ≤ intervalDomainSupNorm f := by
  unfold intervalDomainSupNorm
  by_cases hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|))
  · exact le_csSup_of_le hbdd ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩
      (abs_nonneg _)
  · change 0 ≤ sSup (Set.range fun x : intervalDomain.Point => |f x|)
    rw [Real.sSup_def, dif_neg (by simp [hbdd])]
theorem intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
    {f : intervalDomain.Point → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_bdd : BddAbove (Set.range fun x : intervalDomain.Point => |f x|))
    {pExp rho : ℝ}
    (hpExp : 0 ≤ pExp) (hrho : 0 ≤ rho)
    (hLeftInt :
      IntervalIntegrable
        (intervalDomainLift (fun x => f x ^ (pExp + rho)))
        MeasureTheory.volume 0 1)
    (hPowInt :
      IntervalIntegrable
        (intervalDomainLift (fun x => f x ^ pExp))
        MeasureTheory.volume 0 1) :
    intervalDomain.integral (fun x => f x ^ (pExp + rho)) ≤
      (intervalDomainSupNorm f) ^ rho *
        intervalDomain.integral (fun x => f x ^ pExp) := by
  change intervalDomainIntegral _ ≤ _ * intervalDomainIntegral _
  unfold intervalDomainIntegral
  set M := intervalDomainSupNorm f
  have hRightInt :
      IntervalIntegrable
        (fun y => M ^ rho * intervalDomainLift (fun x => f x ^ pExp) y)
        MeasureTheory.volume 0 1 :=
    hPowInt.const_mul (M ^ rho)
  have hmono :
      (∫ y in (0 : ℝ)..1,
          intervalDomainLift (fun x => f x ^ (pExp + rho)) y) ≤
        ∫ y in (0 : ℝ)..1,
          M ^ rho * intervalDomainLift (fun x => f x ^ pExp) y := by
    refine intervalIntegral.integral_mono_on zero_le_one hLeftInt hRightInt ?_
    intro y hy
    simp only [intervalDomainLift, hy]
    have hfy : 0 ≤ f ⟨y, hy⟩ := hf_nonneg ⟨y, hy⟩
    have hfM : f ⟨y, hy⟩ ≤ M := by
      have : |f ⟨y, hy⟩| ≤ M :=
        le_csSup hf_bdd ⟨⟨y, hy⟩, rfl⟩
      exact le_trans (le_abs_self _) this
    calc
      f ⟨y, hy⟩ ^ (pExp + rho)
          = f ⟨y, hy⟩ ^ pExp * f ⟨y, hy⟩ ^ rho :=
        Real.rpow_add_of_nonneg hfy hpExp hrho
      _ = f ⟨y, hy⟩ ^ rho * f ⟨y, hy⟩ ^ pExp := mul_comm _ _
      _ ≤ M ^ rho * f ⟨y, hy⟩ ^ pExp :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hfy hfM hrho)
          (Real.rpow_nonneg hfy pExp)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
theorem intervalDomain_supNorm_rpow_le_energy_plus_gradient
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hpExp : 0 < pExp) :
    (intervalDomainSupNorm (u t)) ^ pExp ≤
      2 * intervalDomain.integral (fun x => (u t x) ^ pExp) +
      2 * Real.sqrt (intervalDomain.integral (fun x => (u t x) ^ pExp)) *
        Real.sqrt (intervalDomain.integral (fun x =>
          (intervalDomain.gradNorm
            (fun y => (u t y) ^ (pExp / 2)) x) ^ 2)) := by
  let C : ℝ :=
    2 * intervalDomain.integral (fun x => (u t x) ^ pExp) +
      2 * Real.sqrt (intervalDomain.integral (fun x => (u t x) ^ pExp)) *
        Real.sqrt (intervalDomain.integral (fun x =>
          (intervalDomain.gradNorm
            (fun y => (u t y) ^ (pExp / 2)) x) ^ 2))
  have hpExp_pos : 0 < pExp := hpExp
  have hf_pos : ∀ z : intervalDomain.Point, 0 < u t z :=
    fun z => hsol.u_pos_prime ht0 htT
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hchain :=
    intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
      (params := params) (T := T) (pExp := pExp) (u := u) (v := v)
      hsol ht0 htT
  have hcoef : pExp ^ 2 / 4 = (pExp / 2) ^ 2 := by ring
  have hweighted_to_grad :
      (pExp ^ 2 / 4) *
          intervalDomain.integral (fun z =>
            (u t z) ^ (pExp - 2) *
              (intervalDomain.gradNorm (u t) z) ^ 2) =
        intervalDomain.integral (fun z =>
          (intervalDomain.gradNorm
            (fun y => (u t y) ^ (pExp / 2)) z) ^ 2) := by
    rw [hcoef]
    simpa [intervalDomainLpWeightedGradientDissipation] using hchain.symm
  have hY_nonneg :
      0 ≤ intervalDomain.integral (fun z => (u t z) ^ pExp) :=
    intervalDomain_integral_u_rpow_nonneg_of_regularity
      (q := pExp) hsol ht0 htT
  have hG_nonneg :
      0 ≤ intervalDomain.integral (fun z =>
        (intervalDomain.gradNorm
          (fun y => (u t y) ^ (pExp / 2)) z) ^ 2) := by
    rw [hchain]
    exact mul_nonneg (sq_nonneg _) <|
      intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
        (pExp := pExp) hsol ht0 htT
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hsqrt_prod_nonneg :
        0 ≤
          Real.sqrt (intervalDomain.integral (fun z => (u t z) ^ pExp)) *
            Real.sqrt (intervalDomain.integral (fun z =>
              (intervalDomain.gradNorm
                (fun y => (u t y) ^ (pExp / 2)) z) ^ 2)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hY_nonneg, hsqrt_prod_nonneg]
  have hpoint_power :
      ∀ x : intervalDomain.Point, (u t x) ^ pExp ≤ C := by
    intro x
    have hagmon := intervalDomainLift_rpow_agmon_bound
      (q := pExp) hf_pos hC2 x.2
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    rw [hlift] at hagmon
    rw [hweighted_to_grad] at hagmon
    simpa [C] using hagmon
  let R : ℝ := C ^ pExp⁻¹
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact Real.rpow_nonneg hC_nonneg _
  have hR_pow : R ^ pExp = C := by
    dsimp [R]
    exact Real.rpow_inv_rpow hC_nonneg (ne_of_gt hpExp_pos)
  have hpoint : ∀ x : intervalDomain.Point, |u t x| ^ pExp ≤ R ^ pExp := by
    intro x
    have hpos : 0 < u t x := hsol.u_pos_prime ht0 htT
    rw [hR_pow]
    simpa [abs_of_pos hpos] using hpoint_power x
  have hsup_le : intervalDomainSupNorm (u t) ≤ R :=
    intervalDomain_supNorm_le_of_pointwise_power_control
      hpExp_pos hR_nonneg hpoint
  have hsup_nonneg : 0 ≤ intervalDomainSupNorm (u t) :=
    intervalDomainSupNorm_nonneg_local (u t)
  calc
    (intervalDomainSupNorm (u t)) ^ pExp ≤ R ^ pExp :=
      Real.rpow_le_rpow hsup_nonneg hsup_le hpExp_pos.le
    _ = C := hR_pow
end Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
 lemma intervalDomainSupNorm_nonneg_global
    (f : intervalDomain.Point → ℝ) :
    0 ≤ intervalDomainSupNorm f := by
  unfold intervalDomainSupNorm
  by_cases hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|))
  · exact le_csSup_of_le hbdd ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩
      (abs_nonneg _)
  · change 0 ≤ sSup (Set.range fun x : intervalDomain.Point => |f x|)
    rw [Real.sSup_def, dif_neg (by simp [hbdd])]
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {rho p0 C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hrho : 0 < rho)
    (hp0 : max 1 (rho * (p.N : ℝ) / 2) < p0)
    (hseed : ∀ t, 0 < t →
      intervalDomain.integral (fun x => (u t x) ^ p0) ≤ C0) :
    ∀ pExp, p0 ≤ pExp → ∀ eps > 0,
      ∃ Ceps : ℝ, ∀ t, 0 < t →
        intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
          eps * intervalDomain.integral (fun x =>
            (intervalDomain.gradNorm
              (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) + Ceps := by
  intro pExp hpExp eps heps
  let M0 : ℝ := max C0 0
  have hM0_nonneg : 0 ≤ M0 := by
    dsimp [M0]
    exact le_max_right C0 0
  have hseed_bound : ∀ t, 0 < t →
      intervalDomain.integral (fun x => (u t x) ^ p0) ≤ M0 := by
    intro t ht0
    exact (hseed t ht0).trans (le_max_left C0 0)
  have hp0_gt_one : 1 < p0 :=
    lt_of_le_of_lt (le_max_left _ _) hp0
  have hp0_pos : 0 < p0 := lt_trans zero_lt_one hp0_gt_one
  have hpExp_pos : 0 < pExp := lt_of_lt_of_le hp0_pos hpExp
  have hrho_lt_two_p0 : rho < 2 * p0 := by
    have hrhoN_lt : rho * (p.N : ℝ) / 2 < p0 :=
      lt_of_le_of_lt (le_max_right _ _) hp0
    have hN_ge_one_nat : 1 ≤ p.N := Nat.succ_le_of_lt p.hN
    have hN_ge_one : (1 : ℝ) ≤ (p.N : ℝ) := by
      exact_mod_cast hN_ge_one_nat
    have hhalf_le : rho / 2 ≤ rho * (p.N : ℝ) / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hN_ge_one hrho.le]
    nlinarith
  refine ⟨scalarSeedAgmonAbsorbConstant M0 pExp p0 rho eps, ?_⟩
  intro t ht0
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomain p T u v :=
    hglobal.classical hT
  let U : ℝ := intervalDomainSupNorm (u t)
  let S : ℝ := U ^ pExp
  let Y : ℝ := intervalDomain.integral (fun x => (u t x) ^ pExp)
  let G : ℝ := intervalDomain.integral (fun x =>
    (intervalDomain.gradNorm
      (fun y => (u t y) ^ (pExp / 2)) x) ^ 2)
  let seed : ℝ := intervalDomain.integral (fun x => (u t x) ^ p0)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hf_nonneg : ∀ x : intervalDomain.Point, 0 ≤ u t x :=
    fun x => (hsol.u_pos_prime ht0 htT (x := x)).le
  have hf_bdd :
      BddAbove (Set.range fun x : intervalDomain.Point => |u t x|) :=
    Chemotaxis.IntervalDomainExistence.intervalDomain_solution_slice_abs_bddAbove
      hsol ht
  have hp0_nonneg : 0 ≤ p0 := hp0_pos.le
  have hp_minus_nonneg : 0 ≤ pExp - p0 := sub_nonneg.mpr hpExp
  have hhigh_minus_nonneg : 0 ≤ pExp + rho - p0 := by
    linarith [hp_minus_nonneg, hrho.le]
  have hseed_int : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ p0))
      volume 0 1 :=
    intervalDomain_u_rpow_intervalIntegrable_of_regularity
      (q := p0) hsol ht0 htT
  have hY_int : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ pExp))
      volume 0 1 :=
    intervalDomain_u_rpow_intervalIntegrable_of_regularity
      (q := pExp) hsol ht0 htT
  have hhigh_int : IntervalIntegrable
      (intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (pExp + rho)))
      volume 0 1 :=
    intervalDomain_u_rpow_intervalIntegrable_of_regularity
      (q := pExp + rho) hsol ht0 htT
  have hY_left_int : IntervalIntegrable
      (intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (p0 + (pExp - p0))))
      volume 0 1 := by
    have hpow : p0 + (pExp - p0) = pExp := by ring
    simpa [hpow] using hY_int
  have hhigh_left_int : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point =>
        (u t x) ^ (p0 + (pExp + rho - p0)))) volume 0 1 := by
    have hpow : p0 + (pExp + rho - p0) = pExp + rho := by ring
    simpa [hpow] using hhigh_int
  have hU_nonneg : 0 ≤ U := by
    dsimp [U]
    exact intervalDomainSupNorm_nonneg_global (u t)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Real.rpow_nonneg hU_nonneg pExp
  have hY_nonneg : 0 ≤ Y := by
    dsimp [Y]
    exact intervalDomain_integral_u_rpow_nonneg_of_regularity
      (q := pExp) hsol ht0 htT
  have hchain :=
    intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
      (params := p) (T := T) (pExp := pExp) (u := u) (v := v)
      hsol ht0 htT
  have hG_nonneg : 0 ≤ G := by
    dsimp [G]
    rw [hchain]
    exact mul_nonneg (sq_nonneg _) <|
      intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
        (pExp := pExp) hsol ht0 htT
  have hY_raw :=
    intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
      (f := u t) hf_nonneg hf_bdd
      (pExp := p0) (rho := pExp - p0)
      hp0_nonneg hp_minus_nonneg hY_left_int hseed_int
  have hY_seed : Y ≤ U ^ (pExp - p0) * seed := by
    have hpow : p0 + (pExp - p0) = pExp := by ring
    simpa [Y, U, seed, hpow] using hY_raw
  have hU_theta : U ^ (pExp - p0) =
      S ^ ((pExp - p0) / pExp) := by
    have hmul : pExp * ((pExp - p0) / pExp) = pExp - p0 := by
      field_simp [ne_of_gt hpExp_pos]
    calc
      U ^ (pExp - p0) = U ^ (pExp * ((pExp - p0) / pExp)) := by rw [hmul]
      _ = (U ^ pExp) ^ ((pExp - p0) / pExp) := by
        rw [Real.rpow_mul hU_nonneg]
      _ = S ^ ((pExp - p0) / pExp) := rfl
  have hY_le_seed : Y ≤ M0 * S ^ ((pExp - p0) / pExp) := by
    have hseed_t : seed ≤ M0 := by
      dsimp [seed]
      exact hseed_bound t ht0
    have hcoef_nonneg : 0 ≤ U ^ (pExp - p0) :=
      Real.rpow_nonneg hU_nonneg _
    calc
      Y ≤ U ^ (pExp - p0) * seed := hY_seed
      _ ≤ U ^ (pExp - p0) * M0 :=
        mul_le_mul_of_nonneg_left hseed_t hcoef_nonneg
      _ = M0 * S ^ ((pExp - p0) / pExp) := by rw [hU_theta]; ring
  have hsup_step : S ≤ 2 * Y + 2 * Real.sqrt Y * Real.sqrt G := by
    have hstep := intervalDomain_supNorm_rpow_le_energy_plus_gradient
      (params := p) (T := T) (t := t) (pExp := pExp)
      (u := u) (v := v) hsol ht0 htT hpExp_pos
    simpa [S, U, Y, G] using hstep
  have hsqrtY_le : Real.sqrt Y ≤
      Real.sqrt (M0 * S ^ ((pExp - p0) / pExp)) :=
    Real.sqrt_le_sqrt hY_le_seed
  have hYterm_le : 2 * Y ≤
      2 * (M0 * S ^ ((pExp - p0) / pExp)) :=
    mul_le_mul_of_nonneg_left hY_le_seed (by norm_num)
  have hsqrtterm_le : 2 * Real.sqrt Y * Real.sqrt G ≤
      2 * Real.sqrt (M0 * S ^ ((pExp - p0) / pExp)) * Real.sqrt G := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtY_le (Real.sqrt_nonneg G)
    nlinarith
  have hSineq : S ≤
      2 * M0 * S ^ ((pExp - p0) / pExp) +
        2 * Real.sqrt (M0 * S ^ ((pExp - p0) / pExp)) * Real.sqrt G := by
    calc
      S ≤ 2 * Y + 2 * Real.sqrt Y * Real.sqrt G := hsup_step
      _ ≤ 2 * (M0 * S ^ ((pExp - p0) / pExp)) +
          2 * Real.sqrt (M0 * S ^ ((pExp - p0) / pExp)) * Real.sqrt G :=
        add_le_add hYterm_le hsqrtterm_le
      _ = _ := by ring
  have hhigh_raw :=
    intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
      (f := u t) hf_nonneg hf_bdd
      (pExp := p0) (rho := pExp + rho - p0)
      hp0_nonneg hhigh_minus_nonneg hhigh_left_int hseed_int
  have hhigh_seed :
      intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
        U ^ (pExp + rho - p0) * seed := by
    have hpow : p0 + (pExp + rho - p0) = pExp + rho := by ring
    simpa [U, seed, hpow] using hhigh_raw
  have hU_alpha : U ^ (pExp + rho - p0) =
      S ^ ((pExp + rho - p0) / pExp) := by
    have hmul : pExp * ((pExp + rho - p0) / pExp) =
        pExp + rho - p0 := by
      field_simp [ne_of_gt hpExp_pos]
    calc
      U ^ (pExp + rho - p0) =
          U ^ (pExp * ((pExp + rho - p0) / pExp)) := by rw [hmul]
      _ = (U ^ pExp) ^ ((pExp + rho - p0) / pExp) := by
        rw [Real.rpow_mul hU_nonneg]
      _ = S ^ ((pExp + rho - p0) / pExp) := rfl
  have hhigh_le_seed :
      intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
        M0 * S ^ ((pExp + rho - p0) / pExp) := by
    have hseed_t : seed ≤ M0 := by
      dsimp [seed]
      exact hseed_bound t ht0
    have hcoef_nonneg : 0 ≤ U ^ (pExp + rho - p0) :=
      Real.rpow_nonneg hU_nonneg _
    calc
      intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
          U ^ (pExp + rho - p0) * seed := hhigh_seed
      _ ≤ U ^ (pExp + rho - p0) * M0 :=
        mul_le_mul_of_nonneg_left hseed_t hcoef_nonneg
      _ = M0 * S ^ ((pExp + rho - p0) / pExp) := by rw [hU_alpha]; ring
  have hscalar : M0 * S ^ ((pExp + rho - p0) / pExp) ≤
      eps * G + scalarSeedAgmonAbsorbConstant M0 pExp p0 rho eps :=
    scalar_seed_agmon_absorb hM0_nonneg hS_nonneg hG_nonneg
      hp0_pos hpExp hrho hrho_lt_two_p0 heps hSineq
  exact hhigh_le_seed.trans (by simpa [G] using hscalar)
