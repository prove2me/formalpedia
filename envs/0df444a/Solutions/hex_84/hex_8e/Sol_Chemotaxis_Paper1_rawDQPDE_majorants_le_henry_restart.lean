-- Prove2me | solution 1 for Chemotaxis.Paper1.rawDQPDE_majorants_le_henry_restart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:29.648942+00:00
-- url     : https://prove2.me/submissions/4d1c8048-098b-432c-82c2-6fb923d778db

import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
import Definitions.hex_c8.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQScalarization
import Mathlib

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
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The only step dependence in the matched-flux value coefficient is an
exponential of `|h|`; hence its value at step one dominates every canonical
step. -/
theorem matchedFluxQuotientWSquareConstant_le_one
    (p : CMParams) {M Brel DU eta h : ℝ}
    (heta : 0 ≤ eta) (hh_one : |h| ≤ 1) :
    matchedFluxQuotientWSquareConstant p M Brel DU eta h ≤
      matchedFluxQuotientWSquareConstant p M Brel DU eta 1 := by
  have hE : Real.exp (2 * eta * |h|) ≤ Real.exp (2 * eta) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  simp only [matchedFluxQuotientWSquareConstant, abs_one]
  gcongr
/-- Raw-source version of the preceding step-uniform coefficient bound. -/
theorem matchedFluxRawWSquareConstant_le_one
    (p : CMParams) {M Brel DU eta h : ℝ}
    (heta : 0 ≤ eta) (hh_one : |h| ≤ 1) :
    matchedFluxRawWSquareConstant p M Brel DU eta h ≤
      matchedFluxRawWSquareConstant p M Brel DU eta 1 := by
  unfold matchedFluxRawWSquareConstant
  gcongr
  exact matchedFluxQuotientWSquareConstant_le_one p heta hh_one
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineTravelingWavePopulationBUC_apply
    (p : CMParams) {c x : ℝ} {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw) :
    (wholeLineTravelingWavePopulationBUC p hTW hbound hreg).1 x = Uw x := rfl
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
 theorem intervalIntegral_two_affine_sources_eq_henry
    {q K G0 G1 AQ AW L RQ RW F : ℝ} {y : ℝ → ℝ}
    (hq : 0 < q)
    (hy : IntervalIntegrable y volume 0 q)
    (hky : IntervalIntegrable
      (fun τ : ℝ ↦ (q - τ) ^ (-(1 / 2 : ℝ)) * y τ) volume 0 q) :
    K * (∫ τ in (0 : ℝ)..q,
        (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
          (AQ * y τ + AW * F)) +
      ∫ τ in (0 : ℝ)..q, L * (RQ * y τ + RW * F) =
      F * ((K * G0 * AW + L * RW) * q +
        2 * (K * G1 * AW) * Real.sqrt q) +
        ∫ τ in (0 : ℝ)..q,
          ((K * G0 * AQ + L * RQ) +
              (K * G1 * AQ) * (q - τ) ^ (-(1 / 2 : ℝ))) * y τ := by
  let k : ℝ → ℝ := fun τ ↦ (q - τ) ^ (-(1 / 2 : ℝ))
  have hk : IntervalIntegrable k volume 0 q := by
    simpa only [k] using (intervalIntegrable_invSqrt_sub (t := q))
  have h0 : IntervalIntegrable (fun τ : ℝ ↦ (G0 * AQ) * y τ) volume 0 q :=
    hy.const_mul _
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ (G1 * AQ) * (k τ * y τ)) volume 0 q :=
    hky.const_mul _
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ G0 * AW * F) volume 0 q :=
    intervalIntegrable_const
  have h3 : IntervalIntegrable (fun τ : ℝ ↦ (G1 * AW * F) * k τ) volume 0 q :=
    hk.const_mul _
  have hk_mass : (∫ τ in (0 : ℝ)..q, k τ) = 2 * Real.sqrt q := by
    simpa only [k] using intervalIntegral_invSqrt_sub_eq_two_sqrt hq
  have h0_int :
      (∫ τ in (0 : ℝ)..q, (G0 * AQ) * y τ) =
        G0 * AQ * (∫ τ in (0 : ℝ)..q, y τ) := by
    rw [intervalIntegral.integral_const_mul]
  have h1_int :
      (∫ τ in (0 : ℝ)..q, (G1 * AQ) * (k τ * y τ)) =
        G1 * AQ * (∫ τ in (0 : ℝ)..q, k τ * y τ) := by
    rw [intervalIntegral.integral_const_mul]
  have h2_int :
      (∫ _τ in (0 : ℝ)..q, G0 * AW * F) = G0 * AW * F * q := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3_int :
      (∫ τ in (0 : ℝ)..q, (G1 * AW * F) * k τ) =
        G1 * AW * F * (2 * Real.sqrt q) := by
    rw [intervalIntegral.integral_const_mul, hk_mass]
  have hflux :
      (∫ τ in (0 : ℝ)..q,
          (G0 + G1 * k τ) * (AQ * y τ + AW * F)) =
        G0 * AQ * (∫ τ in (0 : ℝ)..q, y τ) +
          G1 * AQ * (∫ τ in (0 : ℝ)..q, k τ * y τ) +
          G0 * AW * F * q +
          G1 * AW * F * (2 * Real.sqrt q) := by
    rw [show (fun τ : ℝ ↦
          (G0 + G1 * k τ) * (AQ * y τ + AW * F)) =
        fun τ : ℝ ↦
          (G0 * AQ) * y τ + (G1 * AQ) * (k τ * y τ) +
            (G0 * AW * F) + (G1 * AW * F) * k τ by
      funext τ
      ring]
    rw [intervalIntegral.integral_add ((h0.add h1).add h2) h3,
      intervalIntegral.integral_add (h0.add h1) h2,
      intervalIntegral.integral_add h0 h1,
      h0_int, h1_int, h2_int, h3_int]
  have hr0 : IntervalIntegrable (fun τ : ℝ ↦ (L * RQ) * y τ) volume 0 q :=
    hy.const_mul _
  have hr1 : IntervalIntegrable (fun _ : ℝ ↦ L * RW * F) volume 0 q :=
    intervalIntegrable_const
  have hreact :
      (∫ τ in (0 : ℝ)..q, L * (RQ * y τ + RW * F)) =
        L * RQ * (∫ τ in (0 : ℝ)..q, y τ) + L * RW * F * q := by
    rw [show (fun τ : ℝ ↦ L * (RQ * y τ + RW * F)) =
        fun τ : ℝ ↦ (L * RQ) * y τ + L * RW * F by
      funext τ
      ring]
    rw [intervalIntegral.integral_add hr0 hr1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hc0 : IntervalIntegrable
      (fun τ : ℝ ↦ (K * G0 * AQ + L * RQ) * y τ) volume 0 q :=
    hy.const_mul _
  have hc1 : IntervalIntegrable
      (fun τ : ℝ ↦ (K * G1 * AQ) * (k τ * y τ)) volume 0 q :=
    hky.const_mul _
  have hconv :
      (∫ τ in (0 : ℝ)..q,
          ((K * G0 * AQ + L * RQ) + (K * G1 * AQ) * k τ) * y τ) =
        (K * G0 * AQ + L * RQ) * (∫ τ in (0 : ℝ)..q, y τ) +
          (K * G1 * AQ) * (∫ τ in (0 : ℝ)..q, k τ * y τ) := by
    rw [show (fun τ : ℝ ↦
          ((K * G0 * AQ + L * RQ) + (K * G1 * AQ) * k τ) * y τ) =
        fun τ : ℝ ↦
          (K * G0 * AQ + L * RQ) * y τ +
            (K * G1 * AQ) * (k τ * y τ) by
      funext τ
      ring]
    rw [intervalIntegral.integral_add hc0 hc1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp only [k] at hflux hconv ⊢
  rw [hflux, hreact, hconv]
  ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open MeasureTheory Real Set
open scoped Interval
open Chemotaxis

theorem solution
    (p : CMParams) {M Brel DU eta c T h a q F : ℝ} {x : ℝ → ℝ}
    (hq : 0 < q) (heta : 0 ≤ eta) (hh : |h| ≤ 1) (hF : 0 ≤ F)
    (hx_int : IntervalIntegrable (fun τ : ℝ ↦ x (a + τ)) volume 0 q)
    (hconv_int : IntervalIntegrable
      (fun τ : ℝ ↦ (q - τ) ^ (-(1 / 2 : ℝ)) * x (a + τ)) volume 0 q)
    (hstep :
      x (a + q) ≤ rawDQHomogeneousMajorant eta c T q F +
        |p.χ| * (∫ s in a..a + q,
          rawDQFluxMajorant p M Brel DU eta c T h (x s) F (a + q - s)) +
        ∫ s in a..a + q,
          rawDQReactionMajorant p M DU eta c T (x s) F) :
    x (a + q) ≤
      rawDQHenryA0 eta c T F * q ^ (-(1 / 2 : ℝ)) +
        rawDQHenryA1 eta c T F +
        F * (rawDQHenryD0 p M Brel DU eta c T * q +
          2 * rawDQHenryD1 p M Brel DU eta c T * Real.sqrt q) +
        ∫ τ in (0 : ℝ)..q,
          (rawDQHenryC0 p M eta c T +
              rawDQHenryC1 p M eta c T *
                (q - τ) ^ (-(1 / 2 : ℝ))) * x (a + τ) := by
  let G : ℝ := capMildGrowthBound eta c T
  let G0 : ℝ := 2 * G * eta
  let G1 : ℝ := 2 * G * (2 / Real.sqrt (4 * Real.pi))
  let AQ : ℝ := Real.sqrt (matchedFluxRawQSquareConstant p M eta)
  let AWh : ℝ := Real.sqrt (matchedFluxRawWSquareConstant p M Brel DU eta h)
  let AW : ℝ := Real.sqrt (matchedFluxRawWSquareConstant p M Brel DU eta 1)
  let L : ℝ := 2 * G
  let RQ : ℝ := Real.sqrt (matchedShiftedReactionRawQSquareConstant p M)
  let RW : ℝ :=
    Real.sqrt (matchedShiftedReactionRawWSquareConstant p M eta DU)
  let y : ℝ → ℝ := fun τ ↦ x (a + τ)
  have hG0 : 0 ≤ G0 := by
    dsimp only [G0, G, capMildGrowthBound]
    positivity
  have hG1 : 0 ≤ G1 := by
    dsimp only [G1, G, capMildGrowthBound]
    positivity
  have hAW : AWh ≤ AW := by
    dsimp only [AWh, AW]
    exact Real.sqrt_le_sqrt
      (matchedFluxRawWSquareConstant_le_one p heta hh)
  have hk : IntervalIntegrable
      (fun τ : ℝ ↦ (q - τ) ^ (-(1 / 2 : ℝ))) volume 0 q :=
    intervalIntegrable_invSqrt_sub
  have hfluxInt : ∀ A : ℝ, IntervalIntegrable
      (fun τ : ℝ ↦
        (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
          (AQ * y τ + A * F)) volume 0 q := by
    intro A
    have h0 : IntervalIntegrable (fun τ : ℝ ↦ (G0 * AQ) * y τ) volume 0 q :=
      hx_int.const_mul _
    have h1 : IntervalIntegrable
        (fun τ : ℝ ↦ (G1 * AQ) *
          ((q - τ) ^ (-(1 / 2 : ℝ)) * y τ)) volume 0 q :=
      hconv_int.const_mul _
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ G0 * A * F) volume 0 q :=
      intervalIntegrable_const
    have h3 : IntervalIntegrable
        (fun τ : ℝ ↦ (G1 * A * F) *
          (q - τ) ^ (-(1 / 2 : ℝ))) volume 0 q :=
      hk.const_mul _
    rw [show (fun τ : ℝ ↦
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + A * F)) =
        fun τ : ℝ ↦
          (G0 * AQ) * y τ +
            (G1 * AQ) * ((q - τ) ^ (-(1 / 2 : ℝ)) * y τ) +
            G0 * A * F +
            (G1 * A * F) * (q - τ) ^ (-(1 / 2 : ℝ)) by
      funext τ
      ring]
    exact ((h0.add h1).add h2).add h3
  have hflux_le :
      (∫ τ in (0 : ℝ)..q,
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + AWh * F)) ≤
        ∫ τ in (0 : ℝ)..q,
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + AW * F) := by
    apply intervalIntegral.integral_mono_on hq.le (hfluxInt AWh) (hfluxInt AW)
    intro τ hτ
    have hk0 : 0 ≤ (q - τ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _
    have hinner : AQ * y τ + AWh * F ≤ AQ * y τ + AW * F := by
      nlinarith [mul_le_mul_of_nonneg_right hAW hF]
    exact mul_le_mul_of_nonneg_left
      hinner (add_nonneg hG0 (mul_nonneg hG1 hk0))
  have hshiftFlux :
      (∫ s in a..a + q,
          rawDQFluxMajorant p M Brel DU eta c T h (x s) F (a + q - s)) =
        ∫ τ in (0 : ℝ)..q,
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + AWh * F) := by
    rw [intervalIntegral_restart_eq]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [rawDQFluxMajorant, G0, G1, G, AQ, AWh, y]
    congr 3
    ring_nf
  have hshiftReact :
      (∫ s in a..a + q,
          rawDQReactionMajorant p M DU eta c T (x s) F) =
        ∫ τ in (0 : ℝ)..q, L * (RQ * y τ + RW * F) := by
    rw [intervalIntegral_restart_eq]
    apply intervalIntegral.integral_congr
    intro τ _
    rfl
  have hsource :
      |p.χ| * (∫ s in a..a + q,
          rawDQFluxMajorant p M Brel DU eta c T h (x s) F (a + q - s)) +
        ∫ s in a..a + q,
          rawDQReactionMajorant p M DU eta c T (x s) F ≤
        F * (rawDQHenryD0 p M Brel DU eta c T * q +
          2 * rawDQHenryD1 p M Brel DU eta c T * Real.sqrt q) +
        ∫ τ in (0 : ℝ)..q,
          (rawDQHenryC0 p M eta c T +
              rawDQHenryC1 p M eta c T *
                (q - τ) ^ (-(1 / 2 : ℝ))) * x (a + τ) := by
    rw [hshiftFlux, hshiftReact]
    calc
      |p.χ| * (∫ τ in (0 : ℝ)..q,
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + AWh * F)) +
          ∫ τ in (0 : ℝ)..q, L * (RQ * y τ + RW * F) ≤
        |p.χ| * (∫ τ in (0 : ℝ)..q,
          (G0 + G1 * (q - τ) ^ (-(1 / 2 : ℝ))) *
            (AQ * y τ + AW * F)) +
          ∫ τ in (0 : ℝ)..q, L * (RQ * y τ + RW * F) := by
            gcongr
      _ = F * (rawDQHenryD0 p M Brel DU eta c T * q +
            2 * rawDQHenryD1 p M Brel DU eta c T * Real.sqrt q) +
          ∫ τ in (0 : ℝ)..q,
            (rawDQHenryC0 p M eta c T +
                rawDQHenryC1 p M eta c T *
                  (q - τ) ^ (-(1 / 2 : ℝ))) * x (a + τ) := by
        simpa only [rawDQHenryC0, rawDQHenryC1, rawDQHenryD0,
          rawDQHenryD1, G0, G1, G, AQ, AW, L, RQ, RW, y] using
          intervalIntegral_two_affine_sources_eq_henry
            (q := q) (K := |p.χ|) (G0 := G0) (G1 := G1)
            (AQ := AQ) (AW := AW) (L := L) (RQ := RQ) (RW := RW)
            (F := F) (y := y) hq hx_int hconv_int
  have hhom :
      rawDQHomogeneousMajorant eta c T q F =
        rawDQHenryA0 eta c T F * q ^ (-(1 / 2 : ℝ)) +
          rawDQHenryA1 eta c T F := by
    simp only [rawDQHomogeneousMajorant, rawDQHenryA0, rawDQHenryA1]
    ring
  rw [hhom] at hstep
  linarith
