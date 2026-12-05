-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualGouBVReachableUpperBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:37.163899+00:00
-- url     : https://prove2.me/submissions/819e96d6-6942-4b2e-a707-688300f88536

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_c5.hex_a7.Thm_Kyprianou_Ch08_StageB_actualBVSourceIncrementBoundV1
import Theorems.hex_31.hex_50.Thm_Kyprianou_Ch08_StageB_deterministicGouBVUpperEnvelopeV1
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y : ℝ)
    (hBV : HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure)
    (hy : M.meanReversion*y < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, GOUPath M y t w <
      bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure / M.meanReversion := by
  let D := M.driver
  let r := M.meanReversion
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  have hr : 0 < r := M.positiveMeanReversion
  have hy' : y < d/r := (lt_div_iff₀ hr).mpr (by simpa [mul_comm] using hy)
  filter_upwards [actualGOUIntegralPathwiseRepresentationV1 Ω P M,
    actualBVSourceIncrementBoundV1 Ω P D hBV,D.levy.cadlag_ae] with w hJ hCap hCad
  intro t
  let f := fun s : ℝ => D.X s.toNNReal w
  have h0 : f 0 = 0 := by simpa [f] using congrFun D.levy.start_zero w
  have hUp (s u : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) : f u-f s ≤ d*(u-s) := by
    have h := hCap s.toNNReal u.toNNReal (Real.toNNReal_mono hsu)
    simp only [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans hsu)] at h
    simpa [f,d,mul_comm] using h
  have hI_base := (gouExponentialPathCorrectionCadlagV1 (fun s => D.X s w) hCad r).1 0 (t : ℝ)
  have hI : IntervalIntegrable (fun s => r*Real.exp (r*s)*f s) volume 0 t :=
    hI_base.congr_uIoo (by
      intro s hs
      rw [uIoo_of_le t.coe_nonneg] at hs
      simp only [f,Real.coe_toNNReal _ hs.1.le])
  have hBound := deterministicGouBVUpperEnvelopeV1 f r d y (t : ℝ) hr t.coe_nonneg h0 hUp hI
  have hEq : GOUPath M y t w =
    Real.exp (-r*(t : ℝ))*(y + (Real.exp (r*(t : ℝ))*f t -
      ∫ s in (0 : ℝ)..(t : ℝ), r*Real.exp (r*s)*f s)) := by
    unfold GOUPath
    rw [hJ t]
    have hInt : (∫ s in (0 : ℝ)..(t : ℝ), r*Real.exp (r*(s.toNNReal : ℝ))*D.X s.toNNReal w) =
      ∫ s in (0 : ℝ)..(t : ℝ), r*Real.exp (r*s)*f s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp only [f,Real.coe_toNNReal _ hs.1]
    simpa [r,D,f,hInt]
  rw [hEq]
  apply hBound.trans_lt
  have h := mul_lt_mul_of_pos_left hy' (Real.exp_pos (-r*(t : ℝ)))
  nlinarith
