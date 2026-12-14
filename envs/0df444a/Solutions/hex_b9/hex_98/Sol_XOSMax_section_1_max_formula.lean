-- Prove2me | solution 1 for XOSMax.section_1_max_formula
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:33:02.929671+00:00
-- url     : https://prove2.me/submissions/73d2dccb-e475-49ad-bbde-15fd33eb8923

import Mathlib
import Definitions.hex_d5.hex_66.Def_XOSMax_Represents

open XOSMax

theorem solution {E : Type} [DecidableEq E] {k : ℕ} (V : Finset E)
    (w : Fin k → E → ℝ) (f : Finset E → ℝ) (hw : Represents w f) :
    (∀ i : Fin k, IsGreatest {s : ℝ | ∃ X ⊆ V, s = ∑ v ∈ X, w i v}
        (∑ v ∈ V, max (w i v) 0)) ∧
    ∃ p : Fin k,
      IsGreatest (Set.range fun i : Fin k => ∑ v ∈ V, max (w i v) 0)
        (∑ v ∈ V, max (w p v) 0) ∧
      IsGreatest {s : ℝ | ∃ X ⊆ V, s = f X} (∑ v ∈ V, max (w p v) 0) ∧
      f (V.filter fun v => 0 < w p v) = ∑ v ∈ V.filter (fun v => 0 < w p v), w p v ∧
      f (V.filter fun v => 0 < w p v) = ∑ v ∈ V, max (w p v) 0 := by
  let M (i : Fin k) := ∑ v ∈ V, max (w i v) 0
  let P (i : Fin k) := V.filter fun v => 0 < w i v
  have hsub (i : Fin k) : P i ⊆ V := Finset.filter_subset _ _
  have hpos (i : Fin k) : (∑ v ∈ P i, w i v) = M i := by
    unfold P M
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : 0 < w i v
    · rw [if_pos hv, max_eq_left hv.le]
    · rw [if_neg hv, max_eq_right (le_of_not_gt hv)]
  have hclause (i : Fin k) :
      IsGreatest {s : ℝ | ∃ X ⊆ V, s = ∑ v ∈ X, w i v} (M i) := by
    refine ⟨⟨P i, hsub i, (hpos i).symm⟩, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    calc
      (∑ v ∈ X, w i v) ≤ ∑ v ∈ X, max (w i v) 0 :=
        Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ M i := Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => le_max_right _ _
  refine ⟨hclause, ?_⟩
  obtain ⟨j, _⟩ := (hw V).1
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ M ⟨j, Finset.mem_univ j⟩
  have hbound (X : Finset E) (hX : X ⊆ V) : f X ≤ M p := by
    obtain ⟨i, hi⟩ := (hw X).1
    exact ((hclause i).2 ⟨X, hX, hi.symm⟩).trans (hp i (Finset.mem_univ i))
  have heq : f (P p) = M p := by
    apply le_antisymm (hbound (P p) (hsub p))
    rw [← hpos p]
    exact (hw (P p)).2 ⟨p, rfl⟩
  refine ⟨p, ⟨⟨p, rfl⟩, ?_⟩, ⟨⟨P p, hsub p, heq.symm⟩, ?_⟩, heq.trans (hpos p).symm, heq⟩
  · rintro _ ⟨i, rfl⟩
    exact hp i (Finset.mem_univ i)
  · rintro _ ⟨X, hX, rfl⟩
    exact hbound X hX
