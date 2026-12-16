-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedGeneratorForcing_data_of_population_H1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:47:45.503499+00:00
-- url     : https://prove2.me/submissions/2db6c690-c1af-48ed-8cb7-1f0a73019ba9

import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Mathlib
import Theorems.hex_48.hex_c6.Thm_Chemotaxis_Paper1_weightedFluxDerivative_data_of_population_H1

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem continuous_reactionFun {a : ℝ} (ha : 0 ≤ a) :
    Continuous (reactionFun a) := by
  unfold reactionFun
  exact continuous_id.mul (continuous_const.sub
    (Real.continuous_rpow_const ha))
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (heta : 0 < eta) (hetaCap : eta < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hforcing_meas : AEStronglyMeasurable
      (weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t) volume) :
    Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x ^ 2) ∧
      (∫ x : ℝ,
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x ^ 2) ≤
        weightedGeneratorForcingH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by
  have hfluxData := weightedFluxDerivative_data_of_population_H1
    p hchi hc heta hetaCap hsol ht0 htT hTW hreg hbound hMChiM
      hu2 hv2 hU2 hV2 huM hvEq hclose hWx2
  have hMChi1 : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hM1 : 1 ≤ M := hMChi1.trans hMChiM
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M :=
    fun x => ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  let chem : ℝ → ℝ := fun x =>
    Real.exp (eta * x) *
      (deriv
          (fun y => (coMovingPath c u t y) ^ p.m *
            deriv (coMovingPath c v t) y) x -
        deriv (fun y => U y ^ p.m * deriv V y) x)
  let react : ℝ → ℝ := fun x =>
    Real.exp (eta * x) *
      (reactionFun p.α (coMovingPath c u t x) -
        reactionFun p.α (U x))
  let force : ℝ → ℝ :=
    weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V t
  let L : ℝ := reactionLip p.α M
  have hL : 0 ≤ L := reactionLip_nonneg p.hα hM0
  have hchemSq : Integrable (fun x : ℝ => chem x ^ 2) := by
    simpa only [chem] using hfluxData.1
  have hreactCont : Continuous react := by
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hru : Continuous (fun x => reactionFun p.α
        (coMovingPath c u t x)) :=
      (continuous_reactionFun (zero_le_one.trans p.hα)).comp hu2.continuous
    have hrU : Continuous (fun x => reactionFun p.α (U x)) :=
      (continuous_reactionFun (zero_le_one.trans p.hα)).comp hU2.continuous
    exact hexp.mul (hru.sub hrU)
  have hreactPoint : ∀ x, react x ^ 2 ≤
      L ^ 2 *
        (Real.exp (2 * eta * x) *
          |coMovingPath c u t x - U x| ^ 2) := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM0 (hUM x) (huM x)
    have habs : |react x| ≤
        L * (Real.exp (eta * x) *
          |coMovingPath c u t x - U x|) := by
      dsimp only [react, L]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        Real.exp (eta * x) *
            |reactionFun p.α (coMovingPath c u t x) -
              reactionFun p.α (U x)| ≤
            Real.exp (eta * x) *
              (reactionLip p.α M *
                |coMovingPath c u t x - U x|) :=
          mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
        _ = reactionLip p.α M *
            (Real.exp (eta * x) *
              |coMovingPath c u t x - U x|) := by ring
    have hs := (sq_le_sq₀ (abs_nonneg (react x))
      (mul_nonneg hL
        (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)))).2 habs
    rw [sq_abs] at hs
    calc
      react x ^ 2 ≤
          (L * (Real.exp (eta * x) *
            |coMovingPath c u t x - U x|)) ^ 2 := hs
      _ = L ^ 2 *
          (Real.exp (2 * eta * x) *
            |coMovingPath c u t x - U x| ^ 2) := by
        rw [mul_pow, mul_pow]
        congr 2
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hreactSq : Integrable (fun x : ℝ => react x ^ 2) := by
    refine (hclose.const_mul (L ^ 2)).mono'
      (hreactCont.aestronglyMeasurable.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hreactPoint x
  have hforceEq : ∀ x, force x = -p.χ * chem x + react x := by
    intro x
    dsimp only [force, chem, react, weightedGeneratorForcing]
    ring
  let major : ℝ → ℝ := fun x =>
    2 * (|p.χ| ^ 2 * chem x ^ 2 + react x ^ 2)
  have hmajor : Integrable major := by
    exact ((hchemSq.const_mul (|p.χ| ^ 2)).add hreactSq).const_mul 2
  have hforcePoint : ∀ x, force x ^ 2 ≤ major x := by
    intro x
    rw [hforceEq x]
    dsimp only [major]
    have hs : (-p.χ * chem x + react x) ^ 2 ≤
        2 * ((-p.χ * chem x) ^ 2 + react x ^ 2) := by
      nlinarith [sq_nonneg (-p.χ * chem x - react x)]
    simpa only [mul_pow, sq_abs, neg_sq] using hs
  have hforceSq : Integrable (fun x : ℝ => force x ^ 2) := by
    refine hmajor.mono' (by (exact hforcing_meas.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hforcePoint x
  refine ⟨by simpa only [force] using hforceSq, ?_⟩
  have hreactIntegral : (∫ x : ℝ, react x ^ 2) ≤
      L ^ 2 * (∫ x : ℝ,
        Real.exp (2 * eta * x) *
          |coMovingPath c u t x - U x| ^ 2) := by
    calc
      (∫ x : ℝ, react x ^ 2) ≤
          ∫ x : ℝ, L ^ 2 *
            (Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2) :=
        integral_mono hreactSq (hclose.const_mul (L ^ 2)) hreactPoint
      _ = L ^ 2 * (∫ x : ℝ,
          Real.exp (2 * eta * x) *
            |coMovingPath c u t x - U x| ^ 2) := by
        rw [integral_const_mul]
  calc
    (∫ x : ℝ,
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x ^ 2) =
        ∫ x : ℝ, force x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ, major x :=
      integral_mono hforceSq hmajor hforcePoint
    _ = 2 * (|p.χ| ^ 2 * (∫ x : ℝ, chem x ^ 2) +
          ∫ x : ℝ, react x ^ 2) := by
      dsimp only [major]
      rw [integral_const_mul, integral_add
        (hchemSq.const_mul (|p.χ| ^ 2)) hreactSq,
        integral_const_mul]
    _ ≤ 2 *
        (|p.χ| ^ 2 *
            weightedFluxDerivativeH1SquareBound p M eta
              (∫ x : ℝ,
                Real.exp (2 * eta * x) *
                  |coMovingPath c u t x - U x| ^ 2)
              (∫ x : ℝ,
                weightedPopulationX eta
                  (coMovingPath c u) U t x ^ 2) +
          L ^ 2 * (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)) := by
      gcongr
      · exact hfluxData.2
    _ = weightedGeneratorForcingH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by
      rfl
