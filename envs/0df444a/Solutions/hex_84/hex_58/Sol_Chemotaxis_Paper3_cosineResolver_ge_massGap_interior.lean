-- Prove2me | solution 1 for Chemotaxis.Paper3.cosineResolver_ge_massGap_interior
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:32:27.705412+00:00
-- url     : https://prove2.me/submissions/4f15b624-58f1-4abd-9ad0-c519dd9d433f

import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_81.hex_bb.Def_Chemotaxis_Paper2_IntervalTruncatedWeakBarrierComparison
import Definitions.hex_2d.hex_c1.Def_Chemotaxis_Paper3_IntervalDomainResolverMassGap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On `1 <= t <= 2` and `|z| <= 1`, the Gaussian is bounded below by the
fixed positive constant `unitWindowHeatKernelFloor`. -/
theorem unitWindowHeatKernelFloor_le_heatKernel
    {t z : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) (hz : z ∈ Icc (-1 : ℝ) 1) :
    unitWindowHeatKernelFloor ≤ heatKernel t z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have hden_floor_pos : 0 < Real.sqrt (8 * Real.pi) := by positivity
  have hzsq : z ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith [hz.2])
      (show 0 ≤ 1 + z by linarith [hz.1])]
  have harg : -(1 : ℝ) / 4 ≤ -z ^ 2 / (4 * t) := by
    have h4t : 0 < 4 * t := by positivity
    rw [le_div_iff₀ h4t]
    nlinarith [hzsq, ht.1]
  have hexp : Real.exp (-(1 : ℝ) / 4) ≤ Real.exp (-z ^ 2 / (4 * t)) :=
    Real.exp_le_exp.mpr harg
  have hrad : 4 * Real.pi * t ≤ 8 * Real.pi := by
    nlinarith [ht.2, hpi]
  have hsqrt : Real.sqrt (4 * Real.pi * t) ≤ Real.sqrt (8 * Real.pi) :=
    Real.sqrt_le_sqrt hrad
  have hinv : 1 / Real.sqrt (8 * Real.pi) ≤
      1 / Real.sqrt (4 * Real.pi * t) := by
    exact one_div_le_one_div_of_le hden_pos hsqrt
  unfold unitWindowHeatKernelFloor heatKernel
  exact mul_le_mul hinv hexp (Real.exp_pos _).le
    (le_of_lt (div_pos zero_lt_one hden_pos))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The full Neumann heat kernel has the same uniform floor on the compact
unit positive-time window. -/
theorem unitWindowHeatKernelFloor_le_intervalNeumannFullKernel
    {t x y : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    unitWindowHeatKernelFloor ≤ intervalNeumannFullKernel t x y := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hxy : x - y ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hfloor := unitWindowHeatKernelFloor_le_heatKernel ht hxy
  rw [intervalNeumannFullKernel]
  have hsumA := latticeGaussianSummable ht0 (x - y)
  have hsumB := latticeGaussianSummable ht0 (x + y)
  have hsum : Summable (fun k : ℤ =>
      heatKernel t (x - y + 2 * (k : ℝ)) +
        heatKernel t (x + y + 2 * (k : ℝ))) := hsumA.add hsumB
  have hterm :
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
          heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) ≤
        ∑' k : ℤ,
          (heatKernel t (x - y + 2 * (k : ℝ)) +
            heatKernel t (x + y + 2 * (k : ℝ))) := by
    simpa using hsum.sum_le_tsum ({(0 : ℤ)} : Finset ℤ)
      (fun k _ => add_nonneg (heatKernel_nonneg ht0 _)
        (heatKernel_nonneg ht0 _))
  have hdirect : heatKernel t (x - y) ≤
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
        heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) := by
    norm_num
    exact heatKernel_nonneg ht0 _
  exact hfloor.trans (hdirect.trans hterm)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Quantitative positivity improvement of the full Neumann semigroup on the
unit positive-time window.  A nonnegative source is bounded below after heat
propagation by the kernel floor times its total mass. -/
theorem unitWindowHeatKernelFloor_mul_integral_le_semigroup
    {t x : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) (hx : x ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} {B : ℝ}
    (hf_int : Integrable f (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_nonneg : ∀ y, y ∈ Icc (0 : ℝ) 1 → 0 ≤ f y)
    (hf_bound : ∀ y, |f y| ≤ B) :
    unitWindowHeatKernelFloor *
        (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) ≤
      intervalFullSemigroupOperator t f x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hK_int := intervalNeumannFullKernel_integrable ht0 x
  have hKf_int : Integrable
      (fun y => intervalNeumannFullKernel t x y * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    have hmul : Integrable
        (fun y => f y * intervalNeumannFullKernel t x y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
      hK_int.bdd_mul hf_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact (hf_bound y).trans (le_abs_self B))
    exact hmul.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hfloor_f_int : Integrable (fun y => unitWindowHeatKernelFloor * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    hf_int.const_mul unitWindowHeatKernelFloor
  calc
    unitWindowHeatKernelFloor *
          (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) =
        ∫ y, unitWindowHeatKernelFloor * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
            rw [integral_const_mul]
    _ ≤ ∫ y, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
      apply integral_mono_ae hfloor_f_int hKf_int
      simp only [Chemotaxis.IntervalDomain.intervalMeasure,
        Chemotaxis.IntervalDomain.intervalSet]
      refine (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_le_mul_of_nonneg_right
        (unitWindowHeatKernelFloor_le_intervalNeumannFullKernel ht hx hy)
        (hf_nonneg y hy)
    _ = intervalFullSemigroupOperator t f x := rfl
end Chemotaxis.Paper3
end
end

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.IntervalDomainResolverStrictPos
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalTruncatedWeakBarrierComparison
open Chemotaxis.PDE (intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hB : 0 ≤ B)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_bound : ∀ y, |f y| ≤ B)
    (hf_int : Integrable f (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitIntervalResolverMassGapConstant p * (∫ y, f y ∂(intervalMeasure 1)) ≤
      ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := by
  let mass : ℝ := ∫ y, f y ∂(intervalMeasure 1)
  let c0 : ℝ := unitWindowHeatKernelFloor * mass
  let Sf : ℝ → ℝ := fun y => intervalFullSemigroupOperator 1 f y
  have hmass : 0 ≤ mass := by
    dsimp [mass]
    exact integral_nonneg hf_nonneg
  have hc0 : 0 ≤ c0 := mul_nonneg unitWindowHeatKernelFloor_pos.le hmass
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * B :=
    cosineCoeffs_abs_le_of_continuous_bounded hf_cont.continuousOn hB
      (fun y _ => hf_bound y)
  have hfsq : Summable (fun n : ℕ => (cosineCoeffs f n) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn hf_cont.continuousOn
  have hSf_cont : Continuous Sf := by
    exact (intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      (t := (1 : ℝ)) (by norm_num) hf_cont hcoeff).continuous
  have hSf_coeff : ∀ n,
      cosineCoeffs Sf n = Real.exp (-unitIntervalCosineEigenvalue n) *
        cosineCoeffs f n := by
    intro n
    simpa [Sf] using cosineCoeffs_semigroup
      (t := (1 : ℝ)) (by norm_num) hf_cont hcoeff n
  have hSf_ge : ∀ y, y ∈ Icc (0 : ℝ) 1 → c0 ≤ Sf y := by
    intro y hy
    simpa [Sf, c0, mass] using
      unitWindowHeatKernelFloor_mul_integral_le_semigroup
        (t := (1 : ℝ)) (x := y) (by norm_num) hy hf_int
        hf_cont.aestronglyMeasurable (fun z _ => hf_nonneg z) hf_bound
  let g : ℝ → ℝ := fun y => max c0 (Sf (clamp01 y))
  have hg_cont : Continuous g := by
    dsimp [g]
    exact continuous_const.max (hSf_cont.comp clamp01_continuous)
  have hg_ge : ∀ y, c0 ≤ g y := fun y => le_max_left _ _
  have hg_eq : ∀ y, y ∈ Icc (0 : ℝ) 1 → g y = Sf y := by
    intro y hy
    dsimp [g]
    rw [clamp01_eq_self hy, max_eq_right (hSf_ge y hy)]
  have hgsub_sq : Summable
      (fun n : ℕ => (cosineCoeffs (fun y => g y - c0) n) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn
      (hg_cont.sub continuous_const).continuousOn
  have hRsf_lower : c0 / p.μ ≤
      ∑' k, cosineCoeffs Sf k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := by
    have h := reconstruction_ge_const p hg_cont hg_ge hgsub_sq hx
    have hcoeff_eq : ∀ k, cosineCoeffs g k = cosineCoeffs Sf k := by
      intro k
      exact cosineCoeffs_congr_on_Icc hg_eq k
    simpa only [hcoeff_eq] using h
  have hSf_sq : Summable (fun n : ℕ => (cosineCoeffs Sf n) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn hSf_cont.continuousOn
  let targetTerm : ℕ → ℝ := fun k =>
    cosineCoeffs f k * unitIntervalCosineMode k x /
      (p.μ + unitIntervalCosineEigenvalue k)
  let heatTailTerm : ℕ → ℝ := fun k =>
    Real.exp (-p.μ) *
      (cosineCoeffs Sf k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k))
  let truncTerm : ℕ → ℝ := fun k =>
    cosineCoeffs f k * unitIntervalCosineMode k x *
      ((1 - Real.exp (-(p.μ + unitIntervalCosineEigenvalue k))) /
        (p.μ + unitIntervalCosineEigenvalue k))
  have htarget_sum : Summable targetTerm := by
    simpa [targetTerm] using summable_resolverTarget (p := p) hfsq x
  have hRsf_sum : Summable (fun k =>
      cosineCoeffs Sf k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) :=
    summable_resolverTarget (p := p) hSf_sq x
  have htail_sum : Summable heatTailTerm := by
    simpa [heatTailTerm] using hRsf_sum.mul_left (Real.exp (-p.μ))
  have hterm : ∀ k, targetTerm k = truncTerm k + heatTailTerm k := by
    intro k
    dsimp only [targetTerm, truncTerm, heatTailTerm]
    rw [hSf_coeff k]
    have hexp : Real.exp (-p.μ) *
        Real.exp (-unitIntervalCosineEigenvalue k) =
      Real.exp (-(p.μ + unitIntervalCosineEigenvalue k)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    have hden : p.μ + unitIntervalCosineEigenvalue k ≠ 0 := by
      apply ne_of_gt
      have hlam : 0 ≤ unitIntervalCosineEigenvalue k := by
        unfold unitIntervalCosineEigenvalue
        positivity
      linarith [p.hμ]
    field_simp [hden]
    ring
  have htrunc_sum : Summable truncTerm := by
    have heq : truncTerm = targetTerm - heatTailTerm := by
      funext k
      have := hterm k
      dsimp only [Pi.sub_apply]
      linarith
    rw [heq]
    exact htarget_sum.sub htail_sum
  have htrunc_nonneg : 0 ≤ ∑' k, truncTerm k := by
    have htrunc := laplaceResolverTrunc_eq_tsum
      (p := p) (â := cosineCoeffs f) hfsq (x := x) (T := (1 : ℝ)) (by norm_num)
    have hnonneg := laplaceHeatTrunc_nonneg
      (p := p) hf_cont hf_nonneg hx (T := (1 : ℝ)) (by norm_num)
    rw [htrunc] at hnonneg
    simpa [truncTerm] using hnonneg
  have hdecomp : (∑' k, targetTerm k) =
      (∑' k, truncTerm k) + Real.exp (-p.μ) *
        (∑' k, cosineCoeffs Sf k * unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) := by
    calc
      (∑' k, targetTerm k) = ∑' k, (truncTerm k + heatTailTerm k) := by
        apply tsum_congr
        intro k
        exact hterm k
      _ = (∑' k, truncTerm k) + ∑' k, heatTailTerm k :=
        htrunc_sum.tsum_add htail_sum
      _ = _ := by simp only [heatTailTerm, tsum_mul_left]
  change unitIntervalResolverMassGapConstant p * mass ≤ ∑' k, targetTerm k
  rw [hdecomp]
  have htail_lower : Real.exp (-p.μ) * (c0 / p.μ) ≤
      Real.exp (-p.μ) *
        (∑' k, cosineCoeffs Sf k * unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) :=
    mul_le_mul_of_nonneg_left hRsf_lower (Real.exp_pos _).le
  have hmain : Real.exp (-p.μ) * (c0 / p.μ) ≤
      (∑' k, truncTerm k) + Real.exp (-p.μ) *
        (∑' k, cosineCoeffs Sf k * unitIntervalCosineMode k x /
          (p.μ + unitIntervalCosineEigenvalue k)) := by
    linarith
  simpa [unitIntervalResolverMassGapConstant, c0, div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using hmain
