-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_terminal_overshoot_path_reward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:29:02.538686+00:00
-- url     : https://prove2.me/submissions/932488f8-fbb8-4d1c-b1eb-8aa3ce9a9272

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_73.hex_64.Thm_rogozinRawPathStrictPassageTerminalBoundEventV1

open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (a y : ℝ) :
    ∃ reward : (ℝ≥0 → ℝ) → ℝ, Measurable reward ∧
      (∀ f, 0 ≤ reward f ∧ reward f ≤ 1) ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T := tauMinus (fun s (_ : Unit) => a + f s) 0 ()
        reward f = if T ≠ ⊤ ∧ -(a + f (T.untopD 0)) ≤ y then 1 else 0 := by
  classical
  obtain ⟨S,hS,hSpec⟩ := rogozinRawPathStrictPassageTerminalBoundEventV1 0 y
  let Q : (ℝ≥0 → ℝ) → ℝ × (ℝ≥0 → ℝ) := fun f => (-a, fun t => -f t)
  have hQ : Measurable Q := measurable_const.prodMk
    (measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg)
  have hM : MeasurableSet (Q ⁻¹' S) := hQ hS
  refine ⟨(Q ⁻¹' S).indicator (fun _ => (1 : ℝ)),
    measurable_const.indicator hM, ?_, ?_⟩
  · intro f
    by_cases hf : f ∈ Q ⁻¹' S <;> simp [hf]
  · intro f hR
    have hSpec' := hSpec (-a) (fun t => -f t) fun t => (hR t).neg
    let T := tauMinus (fun s (_ : Unit) => a + f s) 0 ()
    have hEq : firstEntranceTime (fun t (_ : Unit) => -f t) (-a) (Ioi 0) () = T := by
      unfold firstEntranceTime T tauMinus
      congr 1
      ext t
      simp only [mem_image, mem_setOf_eq, mem_Ioi]
      apply exists_congr
      intro u
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨h1,h3,by linarith⟩
      · rintro ⟨h1,h2,h3⟩
        exact ⟨⟨h1,by linarith⟩,h2⟩
    rw [hEq] at hSpec'
    have hMem : f ∈ Q ⁻¹' S ↔ T ≠ ⊤ ∧ -(a+f (T.untopD 0)) ≤ y := by
      change ((-a,fun t => -f t) ∈ S) ↔ _
      simpa only [neg_add_rev, add_comm] using hSpec'
    simp only [Set.indicator, hMem] <;> rfl
