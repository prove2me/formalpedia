-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:41.470686+00:00
-- url     : https://prove2.me/submissions/d4d9b4a1-8ead-453b-81f5-aff4cf325ac6

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Filtration

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) :
    Monotone (levyNaturalPast X) ∧
    (∀ t, levyNaturalPast X t ≤ m) ∧
    ∀ r t : Time, r ≤ t → @Measurable Ω ℝ (levyNaturalPast X t) inferInstance (X.path r) := by
  let H (t : Time) := fun w : Ω => fun s : {s : Time // s ≤ t} => X.path s.1 w
  have hm (t : Time) : @Measurable Ω _ (levyNaturalPast X t) inferInstance (H t) := by
    exact Measurable.of_comap_le le_rfl
  refine ⟨?_,fun t => (measurable_pi_lambda (H t) (fun s => X.coordinate_measurable s.1)).comap_le,?_⟩
  · intro r t hrt
    let res := fun f : {s : Time // s ≤ t} → ℝ =>
      fun j : {s : Time // s ≤ r} => f ⟨j.1, j.2.trans hrt⟩
    have hres : Measurable res := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (hres.comp (hm t)).comap_le
  · intro r t hrt
    exact (measurable_pi_apply (⟨r,hrt⟩ : {s : Time // s ≤ t})).comp (hm t)
