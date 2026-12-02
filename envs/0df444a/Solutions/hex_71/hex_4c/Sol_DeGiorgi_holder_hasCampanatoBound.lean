-- Prove2me | solution 1 for DeGiorgi.holder_hasCampanatoBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:20.675895+00:00
-- url     : https://prove2.me/submissions/2b86a081-16fb-4346-b9af-e8f5e359b4a4

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    HasCampanatoBound u x₀ R α (C_hold * (2 : ℝ) ^ α) := by
  intro b
  rcases b with ⟨⟨y, r⟩, hbr⟩
  rcases hbr with ⟨hr, hrR, hsub⟩
  let αnn : ℝ≥0 := ⟨α, hα.le⟩
  let Chold : ℝ≥0 := ⟨C_hold, hC_hold⟩
  let B : Set E := Metric.ball y r
  let avg : ℝ := ⨍ z in B, u z ∂volume
  have hBmeas : MeasurableSet B := by
    simpa [B] using (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball y r))
  have hyB : y ∈ B := by
    show y ∈ Metric.ball y r
    exact Metric.mem_ball_self hr
  have hyR : y ∈ Metric.ball x₀ R := hsub hyB
  have hBfin : volume B ≠ ∞ := by
    simpa [B] using (measure_ball_lt_top (μ := volume) (x := y) (r := r)).ne
  have hB0 : volume B ≠ 0 := by
    exact (measure_ball_pos (μ := volume) y hr).ne'
  have hholderB : HolderOnWith Chold αnn u B := by
    intro x hx z hz
    have hChold : ENNReal.ofReal C_hold = (Chold : ℝ≥0∞) := by
      exact ENNReal.ofReal_eq_coe_nnreal hC_hold
    have hdist0 : ENNReal.ofReal (dist (u x) (u z)) ≤
        ENNReal.ofReal C_hold * ENNReal.ofReal (dist x z) ^ α := by
      rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
        ← ENNReal.ofReal_mul hC_hold]
      exact ENNReal.ofReal_le_ofReal <| by
        simpa [Real.dist_eq, dist_eq_norm] using hhold x (hsub hx) z (hsub hz)
    have hdist : ENNReal.ofReal (dist (u x) (u z)) ≤
        (Chold : ℝ≥0∞) * ENNReal.ofReal (dist x z) ^ α := by
      calc
        ENNReal.ofReal (dist (u x) (u z))
            ≤ ENNReal.ofReal C_hold * ENNReal.ofReal (dist x z) ^ α := hdist0
        _ = (Chold : ℝ≥0∞) * ENNReal.ofReal (dist x z) ^ α := by rw [hChold]
    rw [edist_dist, edist_dist]
    exact hdist
  have hcontB : ContinuousOn u B := hholderB.continuousOn (show 0 < αnn by exact hα)
  have hu_int : IntegrableOn u B volume := by
    have hBfin_lt : volume B < ∞ := lt_top_iff_ne_top.2 hBfin
    refine IntegrableOn.of_bound hBfin_lt (hcontB.aestronglyMeasurable hBmeas)
      (‖u y‖ + C_hold * r ^ α) ?_
    filter_upwards [self_mem_ae_restrict hBmeas] with z hz
    have hzR : z ∈ Metric.ball x₀ R := hsub hz
    have hdist_le : dist z y ≤ r := le_of_lt (by simpa [B] using hz)
    have hrpow_le : dist z y ^ α ≤ r ^ α :=
      Real.rpow_le_rpow dist_nonneg hdist_le hα.le
    have hdiff : |u z - u y| ≤ C_hold * r ^ α := by
      calc
        |u z - u y| ≤ C_hold * dist z y ^ α := by
          simpa [Real.dist_eq, dist_eq_norm] using hhold z hzR y hyR
        _ ≤ C_hold * r ^ α := by
          exact mul_le_mul_of_nonneg_left hrpow_le hC_hold
    calc
      ‖u z‖ ≤ |u z - u y| + ‖u y‖ := by
        simpa [Real.dist_eq] using (dist_triangle (u z) (u y) 0)
      _ ≤ ‖u y‖ + C_hold * r ^ α := by
          linarith
  refine ⟨hu_int, ?_⟩
  have hpoint : ∀ x ∈ B, |u x - avg| ≤ C_hold * (2 * r) ^ α := by
    obtain ⟨c, hcB, havg⟩ := MeasureTheory.exists_eq_setAverage
      (μ := volume) (s := B) (f := u) (isConnected_ball hr) hcontB hu_int hBfin hB0
    intro x hx
    have hxR : x ∈ Metric.ball x₀ R := hsub hx
    have hcR : c ∈ Metric.ball x₀ R := hsub hcB
    have hdist_le : dist x c ≤ 2 * r := by
      have hxy : dist x y < r := by simpa [B] using hx
      have hyc : dist c y < r := by simpa [B] using hcB
      have hyc' : dist y c < r := by simpa [dist_comm] using hyc
      have htri : dist x c ≤ dist x y + dist y c := dist_triangle _ _ _
      have hsum : dist x y + dist y c < 2 * r := by
        linarith
      exact htri.trans hsum.le
    calc
      |u x - avg| = |u x - u c| := by
        change |u x - (⨍ z in B, u z ∂volume)| = |u x - u c|
        rw [← havg]
      _ ≤ C_hold * dist x c ^ α := by
          simpa [Real.dist_eq, dist_eq_norm] using hhold x hxR c hcR
      _ ≤ C_hold * (2 * r) ^ α := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hdist_le hα.le) hC_hold
  have hAvgBound : (⨍ x in B, |u x - avg| ∂volume) ≤ C_hold * (2 * r) ^ α := by
    have hg_int : IntegrableOn (fun x => |u x - avg|) B volume := by
      simpa [IntegrableOn, Real.norm_eq_abs, avg] using (hu_int.sub (integrableOn_const hBfin)).norm
    obtain ⟨x', hx'B, hAvgLe⟩ := MeasureTheory.exists_setAverage_le
        (μ := volume) (s := B) (f := fun x => |u x - avg|) hB0 hBfin hg_int
    exact hAvgLe.trans (hpoint x' hx'B)
  have hrpow :
      r⁻¹ ^ α * (2 * r) ^ α = (r⁻¹ * (2 * r)) ^ α := by
    simpa using
      (Real.mul_rpow (x := r⁻¹) (y := 2 * r) (z := α)
        (inv_nonneg.mpr hr.le) (by positivity)).symm
  have hmul : r⁻¹ * (2 * r) = (2 : ℝ) := by
    calc
      r⁻¹ * (2 * r) = 2 * (r⁻¹ * r) := by ring
      _ = 2 := by rw [inv_mul_cancel₀ (ne_of_gt hr), mul_one]
  calc
    r⁻¹ ^ α * (⨍ x in B, |u x - avg| ∂volume)
        ≤ r⁻¹ ^ α * (C_hold * (2 * r) ^ α) := by
        exact mul_le_mul_of_nonneg_left hAvgBound (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
    _ = C_hold * (r⁻¹ ^ α * (2 * r) ^ α) := by ring
    _ = C_hold * ((r⁻¹ * (2 * r)) ^ α) := by rw [hrpow]
    _ = C_hold * (2 : ℝ) ^ α := by rw [hmul]
end DeGiorgi
