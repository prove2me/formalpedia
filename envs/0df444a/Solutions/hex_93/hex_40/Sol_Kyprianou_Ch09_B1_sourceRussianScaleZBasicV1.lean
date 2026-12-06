-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:55.44551+00:00
-- url     : https://prove2.me/submissions/ab4c9856-8d2e-45e5-87ea-6af9d3ccaabf

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The clipped scale primitive is continuous on the full line, is one
on negative arguments, and is at least one for nonnegative discount. -/
theorem solution (q : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q)
    (hW : ContinuousOn W (Ici 0)) (hpos : ∀ u ≥ 0, 0 ≤ W u) :
    Continuous (scaleZ q W) ∧
      (∀ u ≤ 0, scaleZ q W u = 1) ∧ ∀ u, 1 ≤ scaleZ q W u := by
  let V : ℝ → ℝ := fun u => W (max u 0)
  have hmax : Continuous (fun u : ℝ => max u 0) := continuous_id.max continuous_const
  have hV : Continuous V :=
    hW.comp_continuous hmax (fun u => Set.mem_Ici.mpr (le_max_right u 0))
  have hp : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..x, V y) :=
    intervalIntegral.continuous_primitive hV.intervalIntegrable 0
  have he : ∀ x : ℝ, (∫ y in (0 : ℝ)..(max x 0), V y) =
      ∫ y in (0 : ℝ)..(max x 0), W y := by
    intro x
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_max_right x 0)]
    intro y hy
    exact congrArg W (max_eq_left hy.1)
  refine ⟨?_, ?_, ?_⟩
  · unfold scaleZ
    simp_rw [← he]
    exact continuous_const.add (continuous_const.mul (hp.comp hmax))
  · intro u hu
    simp [scaleZ, max_eq_right hu]
  · intro u
    have hn : 0 ≤ ∫ y in (0 : ℝ)..(max u 0), W y :=
      intervalIntegral.integral_nonneg (le_max_right u 0) (fun y hy => hpos y hy.1)
    unfold scaleZ
    exact le_add_of_nonneg_right (mul_nonneg hq hn)
