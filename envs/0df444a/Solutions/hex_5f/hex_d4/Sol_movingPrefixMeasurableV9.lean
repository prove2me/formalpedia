-- Prove2me | solution 1 for movingPrefixMeasurableV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:19:47.681623+00:00
-- url     : https://prove2.me/submissions/249a47fe-bbe6-44a9-909d-5e5f69254135

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (hL : Measurable L) (hN : Measurable N) (r : Nat → WithTop NNReal → NNReal)
    (hr : ∀ n, Measurable (r n)) (hFin : ∀ n, (Set.range (r n)).Finite) :
    ∀ n, Measurable (fun w => (N w).restrict {a | a.1 ≤ r n (L w)}) := by
  classical
  intro n
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let g : W → NNReal := r n ∘ L
  let T := Set.range (r n)
  letI : Fintype T := (hFin n).fintype
  have hg : Measurable g := (hr n).comp hL
  let F (z : T) (w : W) := N w (A ∩ {a | a.1 ≤ z.val})
  have hF (z : T) : Measurable (F z) :=
    (Measure.measurable_coe (hA.inter (measurableSet_le measurable_fst measurable_const))).comp hN
  simp_rw [Measure.restrict_apply hA]
  intro B hB
  have he : (fun w => N w (A ∩ {a | a.1 ≤ r n (L w)})) ⁻¹' B =
      ⋃ z : T, {w | g w = z.val} ∩ (F z ⁻¹' B) := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨⟨g w,Set.mem_range_self (L w)⟩,rfl,hw⟩
    · intro hw
      obtain ⟨z,hz,h⟩ := Set.mem_iUnion.mp hw
      change r n (L w) = z.val at hz
      change N w (A ∩ {a | a.1 ≤ r n (L w)}) ∈ B
      rwa [hz]
  rw [he]
  exact MeasurableSet.iUnion (fun z => (measurableSet_eq_fun hg measurable_const).inter (hF z hB))
