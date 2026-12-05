-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.ou_measurable_raw_path_ito_functional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:35.720128+00:00
-- url     : https://prove2.me/submissions/e42b3b98-cc14-428a-952c-a3e6eca64ef0

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_43.hex_8b.Thm_Kyprianou_Ch08_StageB_gouItoApproxPathwiseRepresentationV1
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution (r : ℝ) (hr : 0 < r) (t : ℝ≥0) :
    let J := fun f : ℝ≥0 → ℝ =>
      limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n t ())
    Measurable J ∧
      (∀ f : ℝ≥0 → ℝ, IsCadlag f → f 0 = 0 →
        J f = Real.exp (r*(t:ℝ))*f t -
          ∫ u in (0:ℝ)..(t:ℝ), r*Real.exp (r*(u.toNNReal:ℝ))*f u.toNNReal) := by
  let L := fun (n : ℕ) (f : ℝ≥0 → ℝ) =>
    gouItoApprox (fun u (_ : Unit) => f u) r n t ()
  have hM (n : ℕ) : Measurable (L n) := by
    unfold L gouItoApprox
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  exact ⟨(StronglyMeasurable.limUnder (l := atTop)
      (fun n => (hM n).stronglyMeasurable)).measurable,
      fun f hf h0 =>
        (Kyprianou.Ch08.StageB.gouItoApproxPathwiseRepresentationV1
          f hf h0 r hr t).limUnder_eq⟩
