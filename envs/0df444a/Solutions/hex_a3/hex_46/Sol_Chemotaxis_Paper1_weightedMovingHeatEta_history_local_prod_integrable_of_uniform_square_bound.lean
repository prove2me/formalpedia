-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:21.290344+00:00
-- url     : https://prove2.me/submissions/4af42db4-208e-4c32-b583-fdcb32a57636

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Definitions.hex_62.hex_51.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- The concrete weighted heat integral only depends on the a.e. class of
its datum. -/
theorem weightedMovingHeatEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatEta eta c t f x =
      weightedMovingHeatEta eta c t g x := by
  unfold weightedMovingHeatEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On every square-integrable measurable field, the total lift is the
canonical lift and hence realizes the field almost everywhere. -/
theorem wholeLineRealL2Total_coe_ae
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ((wholeLineRealL2Total f : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f := by
  rw [wholeLineRealL2Total, dif_pos ⟨hf_meas, hf_sq⟩]
  exact wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The norm of the canonical total `L²` realization is the concrete square
integral whenever the scalar representative is measurable and square
integrable. -/
theorem wholeLineRealL2Total_norm_sq_eq_integral
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ‖wholeLineRealL2Total f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hrep := wholeLineRealL2Total_coe_ae f hf_meas hf_sq
  rw [wholeLineRealL2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [hx]
/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAfin : (volume : Measure ℝ) A < ⊤) :
    Integrable
      (fun z : ℝ × ℝ => A.indicator
        (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) := by
  have _ := har
  let mu : Measure ℝ := volume.restrict (Set.Ioc a r)
  let raw : ℝ × ℝ → ℝ := fun z =>
    weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2
  let B : ℝ :=
    Real.exp (|eta ^ 2 - c * eta| * (r - a)) ^ 2 * C
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hC
  have hmu_fin : mu Set.univ < ⊤ := by
    dsimp only [mu]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  let : IsFiniteMeasure mu := ⟨hmu_fin⟩
  have hslice : ∀ᵐ q ∂mu,
      Integrable (fun x : ℝ => raw (q, x) ^ 2) volume ∧
        (∫ x : ℝ, raw (q, x) ^ 2) ≤ B := by
    have hne : ∀ᵐ q : ℝ ∂mu, q ≠ r := by
      simpa only [mu] using
        (Measure.ae_ne volume r).filter_mono ae_restrict_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne]
      with q hq hqr
    have hqcc : q ∈ Set.Icc a r := ⟨hq.1.le, hq.2⟩
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    let Z : WholeLineRealL2 := wholeLineRealL2Total (f q)
    have hrep : ((Z : ℝ → ℝ) =ᵐ[volume] f q) := by
      exact wholeLineRealL2Total_coe_ae _
        (hf_meas q hqcc) (hf_sq q hqcc)
    have heq : weightedMovingHeatEta eta c (r - q) (Z : ℝ → ℝ) =
        weightedMovingHeatEta eta c (r - q) (f q) := by
      funext x
      exact weightedMovingHeatEta_congr_ae hrep x
    have hdata := weightedMovingHeatEta_l2_data
      (eta := eta) (c := c) hlag Z
    have hnormZ : ‖Z‖ ^ 2 ≤ C := by
      dsimp only [Z]
      rw [wholeLineRealL2Total_norm_sq_eq_integral
        (hf_meas q hqcc) (hf_sq q hqcc)]
      exact hf_le q hqcc
    have hgrowth : weightedMovingHeatGrowth eta c (r - q) ≤
        Real.exp (|eta ^ 2 - c * eta| * (r - a)) := by
      apply weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
      constructor <;> linarith [hq.1, hq.2]
    have hgrowth0 : 0 ≤ weightedMovingHeatGrowth eta c (r - q) :=
      Real.exp_nonneg _
    have hexp0 : 0 ≤
        Real.exp (|eta ^ 2 - c * eta| * (r - a)) := Real.exp_nonneg _
    constructor
    · simpa only [raw, heq] using hdata.2.1
    · have hZint : (∫ x : ℝ, (Z x) ^ 2) = ‖Z‖ ^ 2 :=
        (wholeLineRealL2_norm_sq_eq_integral Z).symm
      calc
        (∫ x : ℝ, raw (q, x) ^ 2) =
            ∫ x : ℝ,
              weightedMovingHeatEta eta c (r - q) (Z : ℝ → ℝ) x ^ 2 := by
          simp only [raw, heq]
        _ ≤ weightedMovingHeatGrowth eta c (r - q) ^ 2 *
              ∫ x : ℝ, (Z x) ^ 2 := hdata.2.2
        _ = weightedMovingHeatGrowth eta c (r - q) ^ 2 * ‖Z‖ ^ 2 := by
          rw [hZint]
        _ ≤ Real.exp (|eta ^ 2 - c * eta| * (r - a)) ^ 2 * C := by
          gcongr
  have hraw_sq_meas : AEStronglyMeasurable (fun z => raw z ^ 2)
      (mu.prod volume) := by
    exact hjoint.pow 2
  have htime_meas : AEStronglyMeasurable
      (fun q => ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume) mu :=
    hraw_sq_meas.norm.integral_prod_right'
  have htime_int : Integrable
      (fun q => ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume) mu := by
    apply Integrable.of_bound htime_meas B
    filter_upwards [hslice] with q hq
    have hnon : 0 ≤ ∫ x : ℝ, ‖raw (q, x) ^ 2‖ ∂volume :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    simpa only [Real.norm_eq_abs, abs_sq] using hq.2
  have hraw_sq_int : Integrable (fun z => raw z ^ 2) (mu.prod volume) := by
    rw [integrable_prod_iff hraw_sq_meas]
    exact ⟨hslice.mono (fun q hq => hq.1), htime_int⟩
  have hraw_mem : MemLp raw 2 (mu.prod volume) :=
    (memLp_two_iff_integrable_sq hjoint).2 (by
      simpa only [mu, raw] using hraw_sq_int)
  let Zprod : Lp ℝ 2 (mu.prod volume) := hraw_mem.toLp raw
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ A
  have hS : MeasurableSet S := MeasurableSet.univ.prod hA
  have hSfin : (mu.prod volume) S ≠ ⊤ := by
    dsimp only [S]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hmu_fin.ne hAfin.ne
  have hZon : IntegrableOn (Zprod : ℝ × ℝ → ℝ) S
      (mu.prod volume) :=
    integrableOn_Lp_of_measure_ne_top Zprod
      fact_one_le_two_ennreal.elim hSfin
  have hrep : ((Zprod : ℝ × ℝ → ℝ) =ᵐ[mu.prod volume] raw) :=
    MemLp.coeFn_toLp hraw_mem
  have hraw_on : IntegrableOn raw S (mu.prod volume) :=
    hZon.congr_fun_ae (hrep.filter_mono ae_restrict_le)
  have hind : Integrable (S.indicator raw) (mu.prod volume) :=
    (integrable_indicator_iff hS).2 hraw_on
  refine hind.congr ?_
  exact Eventually.of_forall fun z => by
    by_cases hz : z.2 ∈ A
    · simp [S, raw, hz]
    · simp [S, raw, hz]
