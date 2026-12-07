-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_natural_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:59:28.453564+00:00
-- url     : https://prove2.me/submissions/9312ea38-22b7-4a6f-bac4-5cee1190d92b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) :
    Monotone (naturalPast Y) ∧
    (∀ t, naturalPast Y t ≤ m) ∧
    ∀ r t : Time, r ≤ t → @Measurable Ω Mass (naturalPast Y t) inferInstance (Y.process r) := by
  let H (t : Time) := fun w : Ω => fun s : {s : Time // s ≤ t} => Y.process s.1 w
  have hm (t : Time) : @Measurable Ω _ (naturalPast Y t) inferInstance (H t) := by
    exact Measurable.of_comap_le le_rfl
  refine ⟨?_,fun t => (measurable_pi_lambda (H t) (fun s => Y.measurable_coordinate s.1)).comap_le,?_⟩
  · intro r t hrt
    let res := fun f : {s : Time // s ≤ t} → Mass =>
      fun j : {s : Time // s ≤ r} => f ⟨j.1, j.2.trans hrt⟩
    have hres : Measurable res := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (hres.comp (hm t)).comap_le
  · intro r t hrt
    exact (measurable_pi_apply (⟨r,hrt⟩ : {s : Time // s ≤ t})).comp (hm t)
