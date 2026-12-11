-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesDiscountedTailSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:33.828226+00:00
-- url     : https://prove2.me/submissions/eb776ad0-1a24-4f08-8e99-5ab2e8c5f737

import Theorems.hex_4a.hex_5f.Thm_Mata2024_Bridges_stieltjesTailPolicyMeasure
import Theorems.hex_64.hex_96.Thm_Mata2024_Bridges_pathMeasureSupportNonnegative
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (A : ℝ≥0→ℝ) (hA : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ≥0) (hT : 0 < T)
    (D K : ℝ→ℝ≥0∞) (hD : Measurable D) (hK : Measurable K)
    (h : ∀ s ≥ 0, D ((T:ℝ)+s) = D T*K s) :
    let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
    let B (s : ℝ≥0) := A (T+s)-l
    (∫⁻ s,D s ∂pathMeasure A) =
      (∫⁻ s in Ico (0:ℝ) (T:ℝ),D s ∂pathMeasure A) +
        D T*(∫⁻ s,K s ∂pathMeasure B) := by
  dsimp only
  let l := leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)
  let B (s : ℝ≥0) := A (T+s)-l
  have H := Mata2024.Bridges.stieltjesTailPolicyMeasure A hA ha hc T hT
  have hS := (Mata2024.Bridges.pathMeasureSupportNonnegative A hA ha hc).1
  have hS' := (Mata2024.Bridges.pathMeasureSupportNonnegative B H.1 H.2.1 H.2.2.1).1
  have hRest : (pathMeasure A).restrict (Iio (T:ℝ)) = (pathMeasure A).restrict (Ico 0 (T:ℝ)) := by
    have H : (pathMeasure A).restrict (Ici 0) = pathMeasure A := Measure.restrict_eq_self_of_ae_mem hS
    conv_lhs => rw [← H,Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext t
    simp [and_comm]
  have hTsplit : pathMeasure A =
      (pathMeasure A).restrict (Ico 0 (T:ℝ))+(pathMeasure B).map (fun s => (T:ℝ)+s) := by
    rw [← H.2.2.2,← hRest,← compl_Iio]
    exact (Measure.restrict_add_restrict_compl measurableSet_Iio).symm
  -- Apply the decomposition only to the integratee measure, not to the right-hand restriction.
  calc
    _ = (∫⁻ s in Ico (0:ℝ) (T:ℝ),D s ∂pathMeasure A) +
        ∫⁻ s,D ((T:ℝ)+s) ∂pathMeasure B := by
      nth_rw 1 [hTsplit]
      have hM : Measurable (fun s : ℝ => (T:ℝ)+s) := measurable_const.add measurable_id
      rw [lintegral_add_measure,lintegral_map hD hM]
    _ = _ := by
      congr 1
      rw [← lintegral_const_mul _ hK]
      exact lintegral_congr_ae (hS'.mono h)
