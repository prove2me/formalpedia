-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflectedStrictPassageTimes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T08:58:15.990186+00:00
-- url     : https://prove2.me/submissions/617deae8-db5f-4679-a974-fb0751c71f08

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith

open scoped NNReal ENNReal
set_option autoImplicit false

/-- Reflect the source driver into the Chapter 8 interval. The two strict
entry times exchange roles without changing time zero, contact, or `⊤`. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (a y z : ℝ) (ω : Ω) :
    Kyprianou.Ch08.tauMinus (fun t w => a - X.path t w) (a - z) ω =
      (Kyprianou.Ch10.StageDExercises.firstAbove X z ω : WithTop ℝ≥0) ∧
    Kyprianou.Ch08.tauPlus (fun t w => a - X.path t w) (a - y) ω =
      (Kyprianou.Ch10.StageDExercises.firstBelow X y ω : WithTop ℝ≥0) := by
  constructor
  · unfold Kyprianou.Ch08.tauMinus Kyprianou.Ch10.StageDExercises.firstAbove
    change sInf (_ : Set (WithTop ℝ≥0)) = sInf (_ : Set (WithTop ℝ≥0))
    congr 1
    ext t
    cases t with
    | top =>
      constructor
      · rintro ⟨u, _, hu, _⟩
        exact False.elim ((WithTop.coe_ne_top : (u : WithTop ℝ≥0) ≠ ⊤) hu)
      · rintro ⟨ht, _, _⟩
        exact False.elim (ht rfl)
    | coe t =>
      change (∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧
        a - X.path u ω < a - z) ↔
          (t : ℝ≥0∞) ≠ ⊤ ∧ 0 < (t : ℝ≥0∞) ∧ z < X.path (t : ℝ≥0∞).toNNReal ω
      rw [ENNReal.toNNReal_coe, ENNReal.coe_pos, and_iff_right ENNReal.coe_ne_top]
      constructor
      · rintro ⟨u, hu, hut, hc⟩
        have e : u = t := WithTop.coe_inj.mp hut
        subst u
        exact ⟨hu, by linarith⟩
      · rintro ⟨ht, hc⟩
        exact ⟨t, ht, rfl, by linarith⟩
  · unfold Kyprianou.Ch08.tauPlus Kyprianou.Ch10.StageDExercises.firstBelow
    change sInf (_ : Set (WithTop ℝ≥0)) = sInf (_ : Set (WithTop ℝ≥0))
    congr 1
    ext t
    cases t with
    | top =>
      constructor
      · rintro ⟨u, _, hu, _⟩
        exact False.elim ((WithTop.coe_ne_top : (u : WithTop ℝ≥0) ≠ ⊤) hu)
      · rintro ⟨ht, _, _⟩
        exact False.elim (ht rfl)
    | coe t =>
      change (∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧
        a - y < a - X.path u ω) ↔
          (t : ℝ≥0∞) ≠ ⊤ ∧ 0 < (t : ℝ≥0∞) ∧ X.path (t : ℝ≥0∞).toNNReal ω < y
      rw [ENNReal.toNNReal_coe, ENNReal.coe_pos, and_iff_right ENNReal.coe_ne_top]
      constructor
      · rintro ⟨u, hu, hut, hc⟩
        have e : u = t := WithTop.coe_inj.mp hut
        subst u
        exact ⟨hu, by linarith⟩
      · rintro ⟨ht, hc⟩
        exact ⟨t, ht, rfl, by linarith⟩
