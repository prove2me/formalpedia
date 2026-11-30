-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_shifted_comparison_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:01.558369+00:00
-- url     : https://prove2.me/submissions/9eeebb64-a42e-40c5-a75b-b244a2fda6a8

import Mathlib

theorem solution (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G) :
    let L : ℝ := sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε}
    -- shifted two-sided comparison bounds the Lévy distance
    (∀ δ η : ℝ, 0 < δ → 0 ≤ η → (∀ y, F y ≤ G (y + δ) + η ∧ G y ≤ F (y + δ) + η) →
      L ≤ max δ η) ∧
    -- the choice `δ = 2 √a` in the proof of Theorem 10
    (∀ a s : ℝ, 0 < a → 0 ≤ s →
      (∀ y, F y ≤ G (y + 2 * Real.sqrt a) + (4 / (2 * Real.sqrt a) * a + s) ∧
        G y ≤ F (y + 2 * Real.sqrt a) + (4 / (2 * Real.sqrt a) * a + s)) →
      L ≤ 2 * Real.sqrt a + s) := by
  intro L
  have key : ∀ δ η : ℝ, 0 < δ → 0 ≤ η → (∀ y, F y ≤ G (y + δ) + η ∧ G y ≤ F (y + δ) + η) →
      L ≤ max δ η := by
    intro δ η hδ hη h
    apply csInf_le ⟨0, fun ε hε => hε.1.le⟩
    refine ⟨lt_max_of_lt_left hδ, fun t => ⟨?_, ?_⟩⟩
    · calc F t ≤ G (t + δ) + η := (h t).1
        _ ≤ G (t + max δ η) + max δ η :=
          add_le_add (hG (by linarith [le_max_left δ η])) (le_max_right _ _)
    · calc G t ≤ F (t + δ) + η := (h t).2
        _ ≤ F (t + max δ η) + max δ η :=
          add_le_add (hF (by linarith [le_max_left δ η])) (le_max_right _ _)
  refine ⟨key, fun a s ha hs h => ?_⟩
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have e : 4 / (2 * Real.sqrt a) * a = 2 * Real.sqrt a := by
    have := Real.sq_sqrt ha.le
    field_simp
    nlinarith
  rw [e] at h
  have := key (2 * Real.sqrt a) (2 * Real.sqrt a + s) (by positivity) (by positivity) h
  calc L ≤ max (2 * Real.sqrt a) (2 * Real.sqrt a + s) := this
    _ = 2 * Real.sqrt a + s := max_eq_right (by linarith)
