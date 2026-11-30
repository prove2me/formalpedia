-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_vw_run_invariant_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:48.004288+00:00
-- url     : https://prove2.me/submissions/224613f7-c94f-4a89-bac2-3005fc4a0c10

import Mathlib

open Finset

theorem solution : ¬ (∀ (γ : ℝ) (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (w₀ : ℝ) (_hw₀ : 0 ≤ w₀) (_hw₁ : w₀ ≤ 1),
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    let I : Multiset (ℝ × ℕ) → ℝ := fun T => (T.map fun q => e q.2 * q.1).sum
    let size : Multiset (ℝ × ℕ) → ℕ := fun T => (T.map Prod.snd).sum
    let step : Multiset (ℝ × ℕ) → Multiset (ℝ × ℕ) → Prop := fun T T' =>
      ∃ w v R, T = (w, v) ::ₘ R ∧ (∀ q ∈ T, e q.2 * q.1 / q.2 ≤ e v * w / v) ∧
        (T' = (w, v + 1) ::ₘ R ∨
          ∃ ws : Multiset ℝ, (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ e (v + 1) * w ∧
            T' = R + ws.map fun x => (x, 1))
    ∀ T, Relation.ReflTransGen step {(w₀, 1)} T → I T ≤ e (size T)) := by
  intro H
  have h := H (1 / 2) (by norm_num) (by norm_num) 1 (by norm_num) le_rfl
    ((({1 / 6, 1 / 6, 1 / 6} : Multiset ℝ)).map fun x => (x, 1))
    (Relation.ReflTransGen.single ⟨1, 1, 0, rfl, fun q hq => by
      rw [Multiset.mem_singleton.1 hq], Or.inr ⟨{1 / 6, 1 / 6, 1 / 6}, by
        intro x hx; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num, by
        simp [Finset.prod_range_succ]; norm_num, by simp⟩⟩)
  simp [Finset.prod_range_succ] at h
  norm_num at h
