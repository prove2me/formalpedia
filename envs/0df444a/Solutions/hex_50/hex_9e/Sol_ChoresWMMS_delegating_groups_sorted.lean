-- Prove2me | solution 1 for ChoresWMMS.delegating_groups_sorted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:20.013798+00:00
-- url     : https://prove2.me/submissions/e5af9cd4-407e-47e1-bc17-5671184ba496

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace DGS

def Inv (S : List ℕ) (a : ℕ) : Prop :=
  S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ x ∈ S, 1 ≤ x ∧ x < a

theorem step (d f : ℕ → ℕ) (S : List ℕ) (i : ℕ) (h : Inv S i) :
    Inv (delegStep d f S i) (i + 1) := by
  obtain ⟨hne, hp, hb⟩ := h
  have hi1 : 1 ≤ i := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hne
    have := hb x hx; omega
  set S₁ := (if ∀ j ∈ S, f j < f i then S ++ [i] else S) with hS₁
  have h1 : S₁ ≠ [] ∧ S₁.Pairwise (· < ·) ∧ ∀ x ∈ S₁, 1 ≤ x ∧ x < i + 1 := by
    by_cases hc : ∀ j ∈ S, f j < f i
    · rw [hS₁, if_pos hc]
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hp, by simp, ?_⟩
        intro a ha b hb'
        simp at hb'; subst hb'; exact (hb a ha).2
      · intro x hx
        simp at hx
        rcases hx with hx | hx
        · have := hb x hx; omega
        · omega
    · rw [hS₁, if_neg hc]
      exact ⟨hne, hp, fun x hx => ⟨(hb x hx).1, by have := hb x hx; omega⟩⟩
  obtain ⟨h1ne, h1p, h1b⟩ := h1
  show Inv (S₁.filter _) (i + 1)
  refine ⟨?_, h1p.filter _, fun x hx => h1b x (List.mem_of_mem_filter hx)⟩
  have hT : S₁.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S₁ h1ne
    exact ⟨x, by simpa using hx⟩
  set M := S₁.toFinset.max' hT
  have hM : M ∈ S₁ := by simpa using S₁.toFinset.max'_mem hT
  intro hnil
  have : M ∈ S₁.filter (fun x => !(S₁.any fun y => decide (x < y ∧ d y ≤ d x))) := by
    rw [List.mem_filter]
    refine ⟨hM, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq,
      not_and, not_le]
    intro y hy hlt
    have : y ≤ M := S₁.toFinset.le_max' y (by simpa using hy)
    omega
  rw [hnil] at this
  simp at this

theorem fold (d f : ℕ → ℕ) : ∀ (k : ℕ) (S : List ℕ) (a : ℕ), Inv S a →
    Inv ((List.range' a k).foldl (delegStep d f) S) (a + k) := by
  intro k
  induction k with
  | zero => intro S a h; simpa using h
  | succ k ih =>
    intro S a h
    rw [List.range'_succ, List.foldl_cons]
    have := ih _ (a + 1) (step d f S a h)
    rwa [show a + 1 + k = a + (k + 1) by omega] at this

end DGS
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DGS in
theorem solution (d f : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K) :
    let D := ChoresWMMS.delegatingGroups d f K
    D ≠ [] ∧ D.Pairwise (· < ·) ∧ ∀ x ∈ D, 1 ≤ x ∧ x ≤ K := by
  intro D
  have h0 : Inv [1] 2 := ⟨by simp, by simp, by simp⟩
  have := fold d f (K - 1) [1] 2 h0
  obtain ⟨a, b, c⟩ := this
  exact ⟨a, b, fun x hx => ⟨(c x hx).1, by have := (c x hx).2; omega⟩⟩
