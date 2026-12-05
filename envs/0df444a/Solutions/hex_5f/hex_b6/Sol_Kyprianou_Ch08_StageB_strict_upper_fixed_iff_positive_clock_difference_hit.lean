-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_upper_fixed_iff_positive_clock_difference_hit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:45.687587+00:00
-- url     : https://prove2.me/submissions/396ac3c6-31e3-428f-b5b2-70f2a16bae68

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08

/-- The finite-valued Brownian clock's fallback value zero cannot
create a positive fixed point. Its fixed points are exactly
the positive zero visits of the clock difference. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (w : Ω) :
    let T : ℝ≥0 → Ω → ℝ := fun s z =>
      if s = 0 then 0 else match firstUpperPassage B (s : ℝ) z with
        | none => 0
        | some r => (r : ℝ)
    (∃ t : ℝ≥0, 0 < t ∧ firstUpperPassage B (t : ℝ) w = (t : WithTop ℝ≥0)) ↔
      hitNegative (fun t z => (t : ℝ) - T t z) 0 w ≠ ⊤ := by
  intro T
  have heq (t : ℝ≥0) (ht : 0 < t) :
      T t w = (t : ℝ) ↔ firstUpperPassage B (t : ℝ) w = (t : WithTop ℝ≥0) := by
    cases he : firstUpperPassage B (t : ℝ) w using WithTop.recTopCoe with
    | top =>
      have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      simp [T, he, ht.ne']
      exact ⟨fun h => False.elim (htp.ne' h.symm),
        fun h => False.elim (WithTop.coe_ne_top h.symm)⟩
    | coe r =>
      simp [T, he, ht.ne']
      exact WithTop.coe_inj.symm
  constructor
  · rintro ⟨t, ht, htFix⟩
    have hV : (t : WithTop ℝ≥0) ∈ {r : WithTop ℝ≥0 | ∃ u : ℝ≥0,
        0 < u ∧ (u : WithTop ℝ≥0) = r ∧ (u : ℝ) - T u w = -(0 : ℝ)} :=
      ⟨t, ht, rfl, by rw [(heq t ht).2 htFix, sub_self, neg_zero]⟩
    exact ne_of_lt ((sInf_le hV).trans_lt (WithTop.coe_lt_top t))
  · intro hn
    unfold hitNegative at hn
    rw [ne_eq, sInf_eq_top] at hn
    push_neg at hn
    obtain ⟨_, ⟨t, ht, _, hV⟩, _⟩ := hn
    exact ⟨t, ht, (heq t ht).mp (sub_eq_zero.mp (by simpa using hV)).symm⟩
