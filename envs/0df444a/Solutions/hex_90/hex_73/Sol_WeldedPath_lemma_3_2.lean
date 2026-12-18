-- Prove2me | solution 1 for WeldedPath.lemma_3_2
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:36.06181+00:00
-- url     : https://prove2.me/submissions/0086fe3c-d097-4025-bf38-ae240f6d6c84

import Mathlib
import Definitions.hex_2a.hex_c3.Def_WeldedPath_gammaCount

set_option linter.unusedSimpArgs false

open WeldedPath
open WeldedInstance

namespace WP32D

/-- A valid welded-tree instance for `n = 1`: trees `0 → {1, 2}` and `3 → {4, 5}`, weld cycle
`1 – 4 – 2 – 5 – 1`, and a proper 3-edge-coloring. -/
def G0 : WeldedInstance 1 where
  weld := {(1, 4), (1, 5), (2, 4), (2, 5)}
  color := fun e => match e with
    | .tree 1 => 0
    | .tree 2 => 1
    | .tree 4 => 0
    | .tree 5 => 1
    | .weld 1 4 => 1
    | .weld 1 5 => 2
    | .weld 2 4 => 2
    | .weld 2 5 => 0
    | _ => 0

lemma hl1 : Nat.log 2 1 = 0 := Nat.log_one_right 2
lemma hl2 : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
lemma hl3 : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

lemma col0 : col 1 0 = 0 := by simp [col, hl1]
lemma col1 : col 1 1 = 1 := by simp [col, hl2]
lemma col2 : col 1 2 = 1 := by simp [col, hl3]
lemma col3 : col 1 3 = 3 := by simp [col, hl1]
lemma col4 : col 1 4 = 2 := by simp [col, hl2]
lemma col5 : col 1 5 = 2 := by simp [col, hl3]

lemma par0 : parent 1 0 = none := by simp [parent, IsVertex, numV, col0]
lemma par1 : parent 1 1 = some 0 := by simp [parent, IsVertex, numV, col1]
lemma par2 : parent 1 2 = some 0 := by simp [parent, IsVertex, numV, col2]
lemma par3 : parent 1 3 = none := by simp [parent, IsVertex, numV, col3]
lemma par4 : parent 1 4 = some 3 := by simp [parent, IsVertex, numV, col4]
lemma par5 : parent 1 5 = some 3 := by simp [parent, IsVertex, numV, col5]

lemma colv (v : ℕ) (hv : v < 6) : col 1 v = if v = 0 then 0 else if v ≤ 2 then 1 else if v = 3 then 3 else 2 := by
  interval_cases v <;> simp [col0, col1, col2, col3, col4, col5]

lemma leaf_iff (v : ℕ) : IsLeaf 1 v ↔ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by
  constructor
  · rintro ⟨hv, hc⟩
    unfold IsVertex numV at hv
    norm_num at hv
    rw [colv v hv] at hc
    interval_cases v <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by unfold IsVertex numV; norm_num, Or.inl col1⟩
    · exact ⟨by unfold IsVertex numV; norm_num, Or.inl col2⟩
    · exact ⟨by unfold IsVertex numV; norm_num, Or.inr col4⟩
    · exact ⟨by unfold IsVertex numV; norm_num, Or.inr col5⟩

lemma adj_of (a b : ℕ) (hab : a ≠ b) (h : (a, b) ∈ G0.weld) : G0.weldGraph.Adj a b := by
  unfold weldGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hab, Or.inl h⟩

lemma reach1 (b : ℕ) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 5) : G0.weldGraph.Reachable 1 b := by
  have h14 : G0.weldGraph.Adj 1 4 := adj_of 1 4 (by norm_num) (by decide)
  have h15 : G0.weldGraph.Adj 1 5 := adj_of 1 5 (by norm_num) (by decide)
  have h24 : G0.weldGraph.Adj 2 4 := adj_of 2 4 (by norm_num) (by decide)
  rcases hb with rfl | rfl | rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact h14.reachable.trans h24.symm.reachable
  · exact h14.reachable
  · exact h15.reachable

lemma isWeld : G0.IsWeld := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [G0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold IsVertex numV; norm_num, by simp [col1, col2],
        by unfold IsVertex numV; norm_num, by simp [col4, col5]⟩
  · intro v hv
    rw [leaf_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  · intro a b ha hb
    rw [leaf_iff] at ha hb
    exact (reach1 a ha).symm.trans (reach1 b hb)

lemma edges_eq : G0.edges = {.tree 1, .tree 2, .tree 4, .tree 5,
    .weld 1 4, .weld 1 5, .weld 2 4, .weld 2 5} := by
  have ht : treeEdges 1 = {.tree 1, .tree 2, .tree 4, .tree 5} := by
    unfold treeEdges
    have hf : (Finset.range (numV 1)).filter (fun v => (parent 1 v).isSome) = {1, 2, 4, 5} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hp⟩
        unfold numV at hv
        norm_num at hv
        interval_cases v <;> simp_all [par0, par3]
      · rintro (rfl | rfl | rfl | rfl) <;>
          refine ⟨by unfold numV; norm_num, ?_⟩ <;> simp [par1, par2, par4, par5]
    rw [hf]
    rfl
  unfold WeldedInstance.edges
  rw [ht]
  rfl

lemma isProper : G0.IsProperColoring := by
  intro e he e' he' hne hv
  obtain ⟨v, hv1, hv2⟩ := hv
  rw [edges_eq] at he he'
  simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Edge.Incident, Edge.tail, Edge.head, par1, par2, par4, par5, Option.getD_some]
    at hv1 hv2 <;>
  first
    | exact absurd rfl hne
    | decide
    | omega

lemma gamma0 : gammaCount G0 false 2 2 = 0 := by
  unfold gammaCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  rw [Finset.mem_range] at hv
  unfold numV at hv
  norm_num at hv
  rintro ⟨hp, hlt, hc, hcol⟩
  unfold exitIdx at hlt
  interval_cases v <;> simp_all [col0, col1, col2, col3, col4, col5] <;> revert hcol <;> decide

lemma ceil43 : ⌈(2 : ℝ) ^ 2 / 3⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

end WP32D

open WP32D in
/-- **Disproof of the formal statement of Lemma 3.2.** For `c = 2n + 1` the natural-number
expression `2 * n - c + 2` evaluates to `2` instead of `1`; with the valid instance `G0` for
`n = 1` the `T_2` clause then claims `γ(α₁, 2) = ⌈4/3⌉ = 2`, while the count is `0`. -/
theorem solution : ¬ (∀ (n : ℕ) (G : WeldedInstance n) (hG : G.IsValid),
    (∀ α₁ : Fin 3, α₁ ≠ G.color (.tree 1) → α₁ ≠ G.color (.tree 2) →
      ∀ α' : Fin 3, ∀ c : ℕ, 1 ≤ c → c ≤ n →
        (gammaCount G true α' c : ℝ) =
          if (Odd c ∧ α' = α₁) ∨ (Even c ∧ α' ≠ α₁) then (⌊(2 : ℝ) ^ c / 3⌋₊ : ℝ)
          else (⌈(2 : ℝ) ^ c / 3⌉₊ : ℝ)) ∧
    (∀ α₁ : Fin 3, α₁ ≠ G.color (.tree (2 ^ (n + 1))) → α₁ ≠ G.color (.tree (2 ^ (n + 1) + 1)) →
      ∀ α' : Fin 3, ∀ c : ℕ, n + 2 ≤ c → c ≤ 2 * n + 1 →
        (gammaCount G false α' (c - 1) : ℝ) =
          if (Odd (2 * n - c + 2) ∧ α' = α₁) ∨ (Even (2 * n - c + 2) ∧ α' ≠ α₁) then
            (⌊(2 : ℝ) ^ (2 * n - c + 2) / 3⌋₊ : ℝ)
          else (⌈(2 : ℝ) ^ (2 * n - c + 2) / 3⌉₊ : ℝ))) := by
  intro h
  have h2 := (h 1 G0 ⟨isWeld, isProper⟩).2 2 (by decide) (by decide) 2 3 (by norm_num) (by norm_num)
  have e1 : 2 * 1 - 3 + 2 = 2 := by norm_num
  have e2 : (3 : ℕ) - 1 = 2 := by norm_num
  rw [e1, e2, gamma0] at h2
  have hne : ¬ ((Odd 2 ∧ (2 : Fin 3) = 2) ∨ (Even 2 ∧ (2 : Fin 3) ≠ 2)) := by decide
  rw [if_neg hne, ceil43] at h2
  norm_num at h2
