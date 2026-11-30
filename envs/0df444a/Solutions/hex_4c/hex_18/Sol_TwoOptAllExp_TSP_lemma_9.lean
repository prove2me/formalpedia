-- Prove2me | solution 1 for TwoOptAllExp.TSP.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:38.31764+00:00
-- url     : https://prove2.me/submissions/a5db5ee6-9675-4fd9-86dc-fdbbc8020f8c

import Mathlib
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Theorems.hex_95.hex_fd.Thm_TwoOptAllExp_TSP_tour_structure
import Definitions.hex_35.hex_de.Def_TwoOptAllExp_TSP_LayerPath

namespace TwoOptAllExp.TSP

open Pt

section TourF

variable {n : ℕ} {s : Var → ℕ}

lemma tourF_mem_fixed {e : Sym2 Pt} (h : e ∈ fixedEdges n) : e ∈ stateEdges n s := by
  unfold stateEdges; simp [h]

lemma tourF_mem_F0 {e : Sym2 Pt} (h : e ∈ pairsF0 s) : e ∈ stateEdges n s := by
  unfold stateEdges; simp [h]

lemma tourF_mem_up {e : Sym2 Pt} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (h : e ∈ pairsUpper s i) :
    e ∈ stateEdges n s := by
  unfold stateEdges
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1]
  exact Or.inl (Or.inr ⟨i, ⟨hi1, by omega⟩, Or.inl h⟩)

lemma tourF_mem_lo {e : Sym2 Pt} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (h : e ∈ pairsLower s i) :
    e ∈ stateEdges n s := by
  unfold stateEdges
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1]
  exact Or.inl (Or.inr ⟨i, ⟨hi1, by omega⟩, Or.inr h⟩)

lemma tourF_mem_topX : s(C n, endX s n) ∈ stateEdges n s := by
  unfold stateEdges; simp

lemma tourF_mem_topY : s(C n, endY s n) ∈ stateEdges n s := by
  unfold stateEdges; simp

lemma tourF_fixed1 {i : ℕ} (hi : i < n) :
    s(A i, A'' i) ∈ fixedEdges n ∧ s(A'' i, A' i) ∈ fixedEdges n ∧
    s(B i, B'' i) ∈ fixedEdges n ∧ s(B'' i, B' i) ∈ fixedEdges n ∧
    s(C i, C'' i) ∈ fixedEdges n ∧ s(C'' i, C' i) ∈ fixedEdges n := by
  unfold fixedEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Or.inl ⟨i, hi, by simp⟩

lemma tourF_fixed2 {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    s(D i, D'' i) ∈ fixedEdges n ∧ s(D'' i, D' i) ∈ fixedEdges n := by
  unfold fixedEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1]
  refine ⟨?_, ?_⟩ <;> exact Or.inr ⟨i, ⟨hi1, by omega⟩, by simp⟩

lemma tourF_cases {e : Sym2 Pt} (h : e ∈ stateEdges n s) :
    e ∈ fixedEdges n ∨ e ∈ pairsF0 s ∨
    (∃ i, 1 ≤ i ∧ i < n ∧ (e ∈ pairsUpper s i ∨ e ∈ pairsLower s i)) ∨
    e = s(C n, endX s n) ∨ e = s(C n, endY s n) := by
  unfold stateEdges at h
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((h | h) | ⟨i, hi, h⟩) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi.1, by omega, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma tourF_fixed_cases {e : Sym2 Pt} (h : e ∈ fixedEdges n) :
    (∃ i < n, e = s(A i, A'' i) ∨ e = s(A'' i, A' i) ∨ e = s(B i, B'' i) ∨ e = s(B'' i, B' i) ∨
      e = s(C i, C'' i) ∨ e = s(C'' i, C' i)) ∨
    (∃ i, 1 ≤ i ∧ i < n ∧ (e = s(D i, D'' i) ∨ e = s(D'' i, D' i))) := by
  unfold fixedEdges at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl ⟨i, hi, h⟩
  · exact Or.inr ⟨i, hi.1, by omega, h⟩

end TourF



lemma tourF_wt_up {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) (hv : ValidStates n s)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) {e : Sym2 Pt} (he : e ∈ pairsUpper s i) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi1, hi2⟩
  have hvi := hv i hi1 hi2
  have hi' : i - 1 + 1 = i := by omega
  unfold pairsUpper at he
  rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h <;>
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endX, endA]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_lo {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) (hv : ValidStates n s)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) {e : Sym2 Pt} (he : e ∈ pairsLower s i) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi1, hi2⟩
  have hB1 : s (.B (i - 1)) < 2 := (hs (.B (i - 1))).1 (by show i - 1 < n; omega)
  have hvi := hv i hi1 hi2
  have h3 : s (.E i) ≠ 2 ∨ s (.B (i - 1)) ≠ 1 ∨ s (.B i) ≠ 0 := by
    by_contra hc; push Not at hc; exact hvi.2.2.1 hc.1 (by rw [hc.2.1, hc.2.2])
  have h4 : (s (.E i) ≠ 3 ∧ s (.E i) ≠ 4) ∨ s (.B i) = 1 := by
    by_cases h : s (.E i) = 3 ∨ s (.E i) = 4
    · exact Or.inr (hvi.2.2.2 h)
    · push Not at h; exact Or.inl h
  clear hvi
  have hi' : i - 1 + 1 = i := by omega
  unfold pairsLower at he
  rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
    with h | h | h | h | h <;>
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endY, endB]) <;> (try split_ifs) <;>
    simp [wtP, wtO, hi1, hi2, hi'] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_F0 {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) {e : Sym2 Pt} (he : e ∈ pairsF0 s) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  unfold pairsF0 at he
  split_ifs at he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    (try simp only [endA, endB]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega

lemma tourF_wt_fixed {n : ℕ} {e : Sym2 Pt} (he : e ∈ fixedEdges n) :
    ∃ p q, e = s(p, q) ∧ (wtP n p q).isSome := by
  unfold fixedEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, _, rfl, ?_⟩ <;>
    simp_all [wtP, wtO] <;> omega

lemma tourF_wt_top {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) :
    (wtP n (C n) (endX s n)).isSome ∧ (wtP n (C n) (endY s n)).isSome := by
  have hn' : n - 1 + 1 = n := by omega
  constructor <;> (try simp only [endY, endX]) <;> (try split_ifs) <;>
    simp_all [wtP, wtO] <;> (try split_ifs) <;> (try simp) <;> omega



section
variable {n : ℕ} {s : Var → ℕ}

lemma tourF_endA_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endA s i, q) ∈ stateEdges n s ∧ q ∉ ifaceA i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hc : s .C0 = 0
    · refine ⟨C 0, tourF_mem_F0 ?_, by simp [ifaceA]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
    · refine ⟨C' 0, tourF_mem_F0 ?_, by simp [ifaceA]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
  · have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi0, hi⟩
    rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
    · refine ⟨endX s i, tourF_mem_up hi0 hi ?_, ?_⟩
      · simp [pairsUpper, h, Sym2.eq_swap]
      · simp only [endX, ifaceA]; split_ifs <;> simp <;> omega
    · refine ⟨D i, tourF_mem_up hi0 hi ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
    · refine ⟨C' i, tourF_mem_up hi0 hi ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]

lemma tourF_endX_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endX s (i + 1), q) ∈ stateEdges n s ∧ q ∉ ifaceA i := by
  rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
  · have hD : s (.D (i + 1)) < 3 := (hs (.D (i + 1))).1 ⟨by omega, hi1⟩
    rcases (show s (.D (i+1)) = 0 ∨ s (.D (i+1)) = 1 ∨ s (.D (i+1)) = 2 by omega) with h | h | h
    · refine ⟨endA s (i + 1), tourF_mem_up (by omega) hi1 ?_, ?_⟩
      · simp [pairsUpper, h]
      · simp only [endA, ifaceA]; split_ifs <;> simp
    · refine ⟨C' (i + 1), tourF_mem_up (by omega) hi1 ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
    · refine ⟨D (i + 1), tourF_mem_up (by omega) hi1 ?_, by simp [ifaceA]⟩
      simp [pairsUpper, h, Sym2.eq_swap]
  · have : i + 1 = n := by omega
    subst this
    exact ⟨C (i + 1), by rw [Sym2.eq_swap]; exact tourF_mem_topX, by simp [ifaceA]⟩

lemma tourF_endB_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endB s i, q) ∈ stateEdges n s ∧ q ∉ ifaceB i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · by_cases hc : s .C0 = 0
    · refine ⟨C' 0, tourF_mem_F0 ?_, by simp [ifaceB]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
    · refine ⟨C 0, tourF_mem_F0 ?_, by simp [ifaceB]⟩
      simp [pairsF0, hc, Sym2.eq_swap]
  · have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi0, hi⟩
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · refine ⟨E i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨E i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨endY s i, tourF_mem_lo hi0 hi ?_, ?_⟩
      · simp [pairsLower, h, Sym2.eq_swap]
      · simp only [endY, ifaceB]; split_ifs <;> simp <;> omega
    · refine ⟨D' i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨C i, tourF_mem_lo hi0 hi ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]

lemma tourF_endY_partner (hs : IsAssignment n s) {i : ℕ} (hi : i < n) :
    ∃ q, s(endY s (i + 1), q) ∈ stateEdges n s ∧ q ∉ ifaceB i := by
  rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
  · have hE : s (.E (i + 1)) < 5 := (hs (.E (i + 1))).1 ⟨by omega, hi1⟩
    rcases (show s (.E (i+1)) = 0 ∨ s (.E (i+1)) = 1 ∨ s (.E (i+1)) = 2 ∨ s (.E (i+1)) = 3 ∨
      s (.E (i+1)) = 4 by omega) with h | h | h | h | h
    · refine ⟨C (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨D' (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨endB s (i + 1), tourF_mem_lo (by omega) hi1 ?_, ?_⟩
      · simp [pairsLower, h]
      · simp only [endB, ifaceB]; split_ifs <;> simp
    · refine ⟨E (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
    · refine ⟨E (i + 1), tourF_mem_lo (by omega) hi1 ?_, by simp [ifaceB]⟩
      simp [pairsLower, h, Sym2.eq_swap]
  · have : i + 1 = n := by omega
    subst this
    exact ⟨C (i + 1), by rw [Sym2.eq_swap]; exact tourF_mem_topY, by simp [ifaceB]⟩

end

lemma tourF_two {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (p : Pt)
    (hp : IsVertex n p = true) :
    ∃ q1 q2, q1 ≠ q2 ∧ s(p, q1) ∈ stateEdges n s ∧ s(p, q2) ∈ stateEdges n s := by
  obtain ⟨k, i⟩ := p
  cases k <;> simp only [IsVertex, decide_eq_true_eq] at hp
  · -- A
    obtain ⟨h1, -, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hA : s (.A i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endA_partner hs hp
      rw [show endA s i = A i by simp [endA, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]), tourF_mem_fixed h1, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endX_partner hs hp
      rw [show endX s (i + 1) = A i by simp [endX, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]), tourF_mem_fixed h1, hq⟩
  · -- A2
    obtain ⟨h1, h2, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    exact ⟨A i, A' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- A1
    obtain ⟨-, h2, -, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hA : s (.A i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endX_partner hs hp
      rw [show endX s (i + 1) = A' i by simp [endX, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endA_partner hs hp
      rw [show endA s i = A' i by simp [endA, hA]] at hq
      exact ⟨A'' i, q, fun h => hq' (h ▸ by simp [ifaceA]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
  · -- B
    obtain ⟨-, -, h1, -, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hB : s (.B i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endB_partner hs hp
      rw [show endB s i = B i by simp [endB, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]), tourF_mem_fixed h1, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endY_partner hs hp
      rw [show endY s (i + 1) = B i by simp [endY, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]), tourF_mem_fixed h1, hq⟩
  · -- B2
    obtain ⟨-, -, h1, h2, -, -⟩ := tourF_fixed1 (n := n) hp
    exact ⟨B i, B' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- B1
    obtain ⟨-, -, -, h2, -, -⟩ := tourF_fixed1 (n := n) hp
    by_cases hB : s (.B i) = 0
    · obtain ⟨q, hq, hq'⟩ := tourF_endY_partner hs hp
      rw [show endY s (i + 1) = B' i by simp [endY, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
    · obtain ⟨q, hq, hq'⟩ := tourF_endB_partner hs hp
      rw [show endB s i = B' i by simp [endB, hB]] at hq
      exact ⟨B'' i, q, fun h => hq' (h ▸ by simp [ifaceB]),
        by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2, hq⟩
  · -- C
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨-, -, -, -, h1, -⟩ := tourF_fixed1 (n := n) (i := 0) (by omega)
      by_cases hc : s .C0 = 0
      · refine ⟨C'' 0, endA s 0, ?_, tourF_mem_fixed h1, tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endA]; split_ifs <;> simp
      · refine ⟨C'' 0, endB s 0, ?_, tourF_mem_fixed h1, tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endB]; split_ifs <;> simp
    rcases Nat.lt_or_ge i n with hin | hin
    · obtain ⟨-, -, -, -, h1, -⟩ := tourF_fixed1 (n := n) hin
      have hE : s (.E i) < 5 := (hs (.E i)).1 ⟨hi0, hin⟩
      rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
        with h | h | h | h | h
      · refine ⟨C'' i, endY s i, ?_, tourF_mem_fixed h1, tourF_mem_lo hi0 hin (by simp [pairsLower, h])⟩
        simp only [endY]; split_ifs <;> simp
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, E i, by simp, tourF_mem_fixed h1, tourF_mem_lo hi0 hin ?_⟩
        simp [pairsLower, h, Sym2.eq_swap]
      · refine ⟨C'' i, endB s i, ?_, tourF_mem_fixed h1, tourF_mem_lo hi0 hin (by simp [pairsLower, h])⟩
        simp only [endB]; split_ifs <;> simp
    · have : i = n := by omega
      subst this
      refine ⟨endX s i, endY s i, ?_, tourF_mem_topX, tourF_mem_topY⟩
      simp only [endX, endY]; split_ifs <;> simp
  · -- C2
    obtain ⟨-, -, -, -, h1, h2⟩ := tourF_fixed1 (n := n) hp
    exact ⟨C i, C' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- C1
    obtain ⟨-, -, -, -, -, h2⟩ := tourF_fixed1 (n := n) hp
    have h2' : s(C' i, C'' i) ∈ stateEdges n s := by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_cases hc : s .C0 = 0
      · refine ⟨C'' 0, endB s 0, ?_, h2', tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endB]; split_ifs <;> simp
      · refine ⟨C'' 0, endA s 0, ?_, h2', tourF_mem_F0 (by simp [pairsF0, hc])⟩
        simp only [endA]; split_ifs <;> simp
    · have hD : s (.D i) < 3 := (hs (.D i)).1 ⟨hi0, hp⟩
      rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
      · exact ⟨C'' i, D i, by simp, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h, Sym2.eq_swap])⟩
      · refine ⟨C'' i, endX s i, ?_, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h])⟩
        simp only [endX]; split_ifs <;> simp
      · refine ⟨C'' i, endA s i, ?_, h2', tourF_mem_up hi0 hp (by simp [pairsUpper, h])⟩
        simp only [endA]; split_ifs <;> simp
  · -- D
    obtain ⟨h1, -⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    have hD : s (.D i) < 3 := (hs (.D i)).1 hp
    rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with h | h | h
    · exact ⟨D'' i, C' i, by simp, tourF_mem_fixed h1,
        tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
    · refine ⟨D'' i, endA s i, ?_, tourF_mem_fixed h1, tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
      simp only [endA]; split_ifs <;> simp
    · refine ⟨D'' i, endX s i, ?_, tourF_mem_fixed h1, tourF_mem_up hp.1 hp.2 (by simp [pairsUpper, h])⟩
      simp only [endX]; split_ifs <;> simp
  · -- D2
    obtain ⟨h1, h2⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    exact ⟨D i, D' i, by simp, by rw [Sym2.eq_swap]; exact tourF_mem_fixed h1, tourF_mem_fixed h2⟩
  · -- D1
    obtain ⟨-, h2⟩ := tourF_fixed2 (n := n) hp.1 hp.2
    have h2' : s(D' i, D'' i) ∈ stateEdges n s := by rw [Sym2.eq_swap]; exact tourF_mem_fixed h2
    have hE : s (.E i) < 5 := (hs (.E i)).1 hp
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
    · refine ⟨D'' i, endY s i, ?_, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
    · refine ⟨D'' i, endB s i, ?_, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · exact ⟨D'' i, E i, by simp, h2', tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h, Sym2.eq_swap])⟩
  · -- E
    have hE : s (.E i) < 5 := (hs (.E i)).1 hp
    rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
      with h | h | h | h | h
    · refine ⟨D' i, endB s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · refine ⟨C i, endB s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endB]; split_ifs <;> simp
    · exact ⟨C i, D' i, by simp, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
    · refine ⟨C i, endY s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp
    · refine ⟨D' i, endY s i, ?_, tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h]),
        tourF_mem_lo hp.1 hp.2 (by simp [pairsLower, h])⟩
      simp only [endY]; split_ifs <;> simp


lemma tourF_len_upper (s : Var → ℕ) (i : ℕ) : (pairsUpper s i).length = 2 := by
  unfold pairsUpper; split <;> rfl

lemma tourF_len_lower (s : Var → ℕ) (i : ℕ) : (pairsLower s i).length = 3 := by
  unfold pairsLower; split <;> rfl

lemma tourF_len_F0 (s : Var → ℕ) : (pairsF0 s).length = 2 := by
  unfold pairsF0; split_ifs <;> rfl

lemma tourF_card_le {n : ℕ} (hn : 1 ≤ n) (s : Var → ℕ) : (stateEdges n s).card ≤ 13 * n - 3 := by
  unfold stateEdges
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  simp [fixedEdges, List.length_flatMap, tourF_len_upper, tourF_len_lower, tourF_len_F0]
  omega

lemma tourF_handshake {V : Type} [Fintype V] [DecidableEq V] (H : Finset (Sym2 V))
    (hd : ∀ e ∈ H, ¬ e.IsDiag) :
    ∑ v, (H.filter (fun e => v ∈ e)).card = 2 * H.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hd _ he
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun v => v ∈ s(a, b))) = {a, b} := by
      ext v; simp
    rw [this, Finset.card_pair hab]; simp

lemma tourF_sub {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (hv : ValidStates n s) :
    ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have h1 : s(u.1, v.1) ∈ stateEdges n s := by rw [← raw_tourOf n hn s, mem_raw_mk]; exact he
    have hw : ∃ p q, s(u.1, v.1) = s(p, q) ∧ (wtP n p q).isSome := by
      rcases tourF_cases h1 with h | h | ⟨i, hi1, hi2, h | h⟩ | h | h
      · exact tourF_wt_fixed h
      · exact tourF_wt_F0 hn h
      · exact tourF_wt_up hs hv hi1 hi2 h
      · exact tourF_wt_lo hs hv hi1 hi2 h
      · exact ⟨_, _, h, (tourF_wt_top (s := s) hn).1⟩
      · exact ⟨_, _, h, (tourF_wt_top (s := s) hn).2⟩
    obtain ⟨p, q, hpq, hw⟩ := hw
    rw [SimpleGraph.mem_edgeSet, G_adj_iff n hn]
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hw
    · rw [h1, h2, wtP_comm]; exact hw

lemma tourF_deg {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s) (hv : ValidStates n s)
    (v : Vtx n) : ((tourOf n s).filter (fun e => v ∈ e)).card = 2 := by
  have hd : ∀ e ∈ tourOf n s, ¬ e.IsDiag := fun e he =>
    (G n).not_isDiag_of_mem_edgeSet (tourF_sub hn hs hv e he)
  have hge : ∀ w : Vtx n, 2 ≤ ((tourOf n s).filter (fun e => w ∈ e)).card := by
    intro w
    obtain ⟨q1, q2, hne, h1, h2⟩ := tourF_two hn hs w.1 (mem_vertices_iff.1 w.2)
    have hq1 : q1 ∈ vertices n := stateEdges_mem_vertices n hn s _ h1 q1 (Sym2.mem_mk_right _ _)
    have hq2 : q2 ∈ vertices n := stateEdges_mem_vertices n hn s _ h2 q2 (Sym2.mem_mk_right _ _)
    have m1 : s(w, ⟨q1, hq1⟩) ∈ tourOf n s := by
      rw [← mem_raw_mk, raw_tourOf n hn s]; exact h1
    have m2 : s(w, ⟨q2, hq2⟩) ∈ tourOf n s := by
      rw [← mem_raw_mk, raw_tourOf n hn s]; exact h2
    have hne' : s(w, (⟨q1, hq1⟩ : Vtx n)) ≠ s(w, ⟨q2, hq2⟩) := by
      intro h; rw [Sym2.congr_right] at h; exact hne (congrArg Subtype.val h)
    calc 2 = ({s(w, ⟨q1, hq1⟩), s(w, ⟨q2, hq2⟩)} : Finset (Sym2 (Vtx n))).card :=
          (Finset.card_pair hne').symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [m1, m2]
  have hsum := tourF_handshake (tourOf n s) hd
  have hcard : (tourOf n s).card ≤ Fintype.card (Vtx n) := by
    rw [← card_raw, raw_tourOf n hn s, card_Vtx n hn]; exact tourF_card_le hn s
  by_contra hne
  have hlt : ∑ _w : Vtx n, 2 < ∑ w : Vtx n, ((tourOf n s).filter (fun e => w ∈ e)).card :=
    Finset.sum_lt_sum (fun w _ => hge w) ⟨v, Finset.mem_univ _, lt_of_le_of_ne (hge v) (Ne.symm hne)⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega


/-- Reachability of a named point from the root `r` in the graph of `tourOf n s`. -/
def tourF_R (n : ℕ) (s : Var → ℕ) (r : Vtx n) (p : Pt) : Prop :=
  ∃ hp : p ∈ vertices n,
    (SimpleGraph.fromEdgeSet ((tourOf n s : Finset (Sym2 (Vtx n))) : Set (Sym2 (Vtx n)))).Reachable
      r ⟨p, hp⟩

lemma tourF_st {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n)
    (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) {r : Vtx n} {p q : Pt}
    (h : s(p, q) ∈ stateEdges n s) (hp : tourF_R n s r p) : tourF_R n s r q := by
  obtain ⟨hpv, hr⟩ := hp
  have hqv : q ∈ vertices n := stateEdges_mem_vertices n hn s _ h q (Sym2.mem_mk_right _ _)
  refine ⟨hqv, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  have hm : s((⟨p, hpv⟩ : Vtx n), ⟨q, hqv⟩) ∈ tourOf n s := by
    rw [← mem_raw_mk, raw_tourOf n hn s]; exact h
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨hm, ((G n).mem_edgeSet.1 (hsub _ hm)).ne⟩

lemma tourF_layer {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) {r : Vtx n} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < n)
    (ha : tourF_R n s r (endA s i)) (hb : tourF_R n s r (endB s i)) :
    tourF_R n s r (endX s i) ∧ tourF_R n s r (endY s i) ∧ tourF_R n s r (C' i) ∧
    tourF_R n s r (C'' i) ∧ tourF_R n s r (C i) ∧ tourF_R n s r (D i) ∧ tourF_R n s r (D'' i) ∧
    tourF_R n s r (D' i) ∧ tourF_R n s r (E i) := by
  have st : ∀ {p q : Pt}, s(p, q) ∈ stateEdges n s → tourF_R n s r p → tourF_R n s r q :=
    fun h hp => tourF_st hn hsub h hp
  have st' : ∀ {p q : Pt}, s(p, q) ∈ stateEdges n s → tourF_R n s r q → tourF_R n s r p :=
    fun h hp => tourF_st hn hsub (by rwa [Sym2.eq_swap]) hp
  have hu : ∀ e ∈ pairsUpper s i, e ∈ stateEdges n s := fun e he => tourF_mem_up hi1 hi2 he
  have hl : ∀ e ∈ pairsLower s i, e ∈ stateEdges n s := fun e he => tourF_mem_lo hi1 hi2 he
  obtain ⟨-, -, -, -, f1', f2'⟩ := tourF_fixed1 (n := n) hi2
  obtain ⟨f3', f4'⟩ := tourF_fixed2 (n := n) hi1 hi2
  have f1 := tourF_mem_fixed (s := s) f1'
  have f2 := tourF_mem_fixed (s := s) f2'
  have f3 := tourF_mem_fixed (s := s) f3'
  have f4 := tourF_mem_fixed (s := s) f4'
  have hD3 : s (.D i) < 3 := (hs (.D i)).1 ⟨hi1, hi2⟩
  have hE5 : s (.E i) < 5 := (hs (.E i)).1 ⟨hi1, hi2⟩
  have hvi := (hv i hi1 hi2).1
  rcases (show s (.D i) = 0 ∨ s (.D i) = 1 ∨ s (.D i) = 2 by omega) with hD | hD | hD <;>
  rcases (show s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 by omega)
    with hE | hE | hE | hE | hE
  · -- D=0 E=0
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r4 := st' f4 r3
    have r5 := st' f3 r4
    have r6 := st (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st' f2 r6
    have r8 := st' f1 r7
    have r9 := st (hl s(C i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r6, r7, r8, r5, r4, r3, r2⟩
  · -- D=0 E=1
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r4 := st f1 r3
    have r5 := st f2 r4
    have r6 := st' (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st f3 r6
    have r8 := st f4 r7
    have r9 := st (hl s(D' i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r5, r4, r3, r6, r7, r8, r2⟩
  · simp [hD, hE] at hvi
  · -- D=0 E=3
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(D' i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f4 r2
    have r4 := st' f3 r3
    have r5 := st (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st' f2 r5
    have r7 := st' f1 r6
    have r8 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r7
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r5, r6, r7, r4, r3, r2, r8⟩
  · -- D=0 E=4
    have r1 := st' (hu s(endX s i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(C i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f1 r2
    have r4 := st f2 r3
    have r5 := st' (hu s(D i, C' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st f3 r5
    have r7 := st f4 r6
    have r8 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r7
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r1, r9, r4, r3, r2, r5, r6, r7, r8⟩
  · simp [hD, hE] at hvi
  · -- D=1 E=1
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f3 r1
    have r4 := st f4 r3
    have r5 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r6 := st (hl s(D' i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r7 := st f1 r5
    have r8 := st f2 r7
    have r9 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r6, r8, r7, r5, r1, r3, r4, r2⟩
  · -- D=1 E=2
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(endY s i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f3 r1
    have r4 := st f4 r3
    have r5 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st f1 r6
    have r8 := st f2 r7
    have r9 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r2, r8, r7, r6, r1, r3, r4, r5⟩
  · simp [hD, hE] at hvi
  · -- D=1 E=4
    have r1 := st' (hu s(D i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(C i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st f1 r2
    have r4 := st f2 r3
    have r5 := st f3 r1
    have r6 := st f4 r5
    have r7 := st (hu s(C' i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r8 := st' (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r6
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r7, r9, r4, r3, r2, r1, r5, r6, r8⟩
  · -- D=2 E=0
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(E i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r2
    have r5 := st' f1 r3
    have r6 := st' f4 r4
    have r7 := st (hl s(C i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r8 := st' f3 r6
    have r9 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r7, r1, r3, r5, r8, r6, r4, r2⟩
  · simp [hD, hE] at hvi
  · -- D=2 E=2
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(endY s i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st' f1 r3
    have r5 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r4
    have r6 := st (hl s(E i, D' i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r7 := st' f4 r6
    have r8 := st' f3 r7
    have r9 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r9, r2, r1, r3, r4, r8, r7, r6, r5⟩
  · -- D=2 E=3
    have r1 := st' (hu s(C' i, endA s i) (by simp [pairsUpper, pairsLower, hD, hE])) ha
    have r2 := st' (hl s(D' i, endB s i) (by simp [pairsUpper, pairsLower, hD, hE])) hb
    have r3 := st' f2 r1
    have r4 := st' f4 r2
    have r5 := st' f1 r3
    have r6 := st' f3 r4
    have r7 := st (hu s(D i, endX s i) (by simp [pairsUpper, pairsLower, hD, hE])) r6
    have r8 := st' (hl s(E i, C i) (by simp [pairsUpper, pairsLower, hD, hE])) r5
    have r9 := st (hl s(E i, endY s i) (by simp [pairsUpper, pairsLower, hD, hE])) r8
    exact ⟨r7, r9, r1, r3, r5, r6, r4, r2, r8⟩
  · simp [hD, hE] at hvi


lemma tourF_ifA {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet)
    {r : Vtx n} {i : ℕ} (hi : i < n) (h : tourF_R n s r (endA s i) ∨ tourF_R n s r (endX s (i + 1))) :
    tourF_R n s r (A i) ∧ tourF_R n s r (A'' i) ∧ tourF_R n s r (A' i) := by
  obtain ⟨f1, f2, -, -, -, -⟩ := tourF_fixed1 (n := n) hi
  have g1 := tourF_mem_fixed (s := s) f1
  have g2 := tourF_mem_fixed (s := s) f2
  by_cases hA : s (.A i) = 0
  · have e1 : endA s i = A i := by simp [endA, hA]
    have e2 : endX s (i + 1) = A' i := by simp [endX, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
  · have e1 : endA s i = A' i := by simp [endA, hA]
    have e2 : endX s (i + 1) = A i := by simp [endX, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩

lemma tourF_ifB {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet)
    {r : Vtx n} {i : ℕ} (hi : i < n) (h : tourF_R n s r (endB s i) ∨ tourF_R n s r (endY s (i + 1))) :
    tourF_R n s r (B i) ∧ tourF_R n s r (B'' i) ∧ tourF_R n s r (B' i) := by
  obtain ⟨-, -, f1, f2, -, -⟩ := tourF_fixed1 (n := n) hi
  have g1 := tourF_mem_fixed (s := s) f1
  have g2 := tourF_mem_fixed (s := s) f2
  by_cases hA : s (.B i) = 0
  · have e1 : endB s i = B i := by simp [endB, hA]
    have e2 : endY s (i + 1) = B' i := by simp [endY, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
  · have e1 : endB s i = B' i := by simp [endB, hA]
    have e2 : endY s (i + 1) = B i := by simp [endY, hA]
    rw [e1, e2] at h
    rcases h with h | h
    · have h2 := tourF_st hn hsub (by rwa [Sym2.eq_swap]) h
      exact ⟨tourF_st hn hsub (by rwa [Sym2.eq_swap]) h2, h2, h⟩
    · have h2 := tourF_st hn hsub g1 h
      exact ⟨h, h2, tourF_st hn hsub g2 h2⟩

lemma tourF_endA_of {n : ℕ} {s : Var → ℕ} {r : Vtx n} {i : ℕ}
    (h1 : tourF_R n s r (A i)) (h2 : tourF_R n s r (A' i)) : tourF_R n s r (endA s i) := by
  simp only [endA]; split_ifs <;> assumption

lemma tourF_endB_of {n : ℕ} {s : Var → ℕ} {r : Vtx n} {i : ℕ}
    (h1 : tourF_R n s r (B i)) (h2 : tourF_R n s r (B' i)) : tourF_R n s r (endB s i) := by
  simp only [endB]; split_ifs <;> assumption

lemma tourF_ifaces {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) (r : Vtx n)
    (hr : tourF_R n s r (C n)) :
    ∀ d, d < n → (tourF_R n s r (A (n - 1 - d)) ∧ tourF_R n s r (A'' (n - 1 - d)) ∧
      tourF_R n s r (A' (n - 1 - d))) ∧ (tourF_R n s r (B (n - 1 - d)) ∧
      tourF_R n s r (B'' (n - 1 - d)) ∧ tourF_R n s r (B' (n - 1 - d))) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hX : tourF_R n s r (endX s n) := tourF_st hn hsub tourF_mem_topX hr
    have hY : tourF_R n s r (endY s n) := tourF_st hn hsub tourF_mem_topY hr
    have hn' : n - 1 - 0 + 1 = n := by omega
    rw [show endX s n = endX s (n - 1 - 0 + 1) by rw [hn']] at hX
    rw [show endY s n = endY s (n - 1 - 0 + 1) by rw [hn']] at hY
    exact ⟨tourF_ifA hn hsub (by omega) (Or.inr hX), tourF_ifB hn hsub (by omega) (Or.inr hY)⟩
  | succ d ih =>
    intro hd
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := ih (by omega)
    obtain ⟨hX, hY, -⟩ := tourF_layer hn hs hv hsub (i := n - 1 - d) (by omega) (by omega)
      (tourF_endA_of a1 a3) (tourF_endB_of b1 b3)
    have he : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
    rw [show endX s (n - 1 - d) = endX s (n - 1 - (d + 1) + 1) by rw [he]] at hX
    rw [show endY s (n - 1 - d) = endY s (n - 1 - (d + 1) + 1) by rw [he]] at hY
    exact ⟨tourF_ifA hn hsub (by omega) (Or.inr hX), tourF_ifB hn hsub (by omega) (Or.inr hY)⟩

lemma tourF_all {n : ℕ} {s : Var → ℕ} (hn : 1 ≤ n) (hs : IsAssignment n s)
    (hv : ValidStates n s) (hsub : ∀ e ∈ tourOf n s, e ∈ (G n).edgeSet) (r : Vtx n)
    (hr : tourF_R n s r (C n)) (p : Pt) (hp : IsVertex n p = true) : tourF_R n s r p := by
  have hI : ∀ i, i < n → (tourF_R n s r (A i) ∧ tourF_R n s r (A'' i) ∧ tourF_R n s r (A' i)) ∧
      (tourF_R n s r (B i) ∧ tourF_R n s r (B'' i) ∧ tourF_R n s r (B' i)) := by
    intro i hi
    have := tourF_ifaces hn hs hv hsub r hr (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this
  have hL : ∀ i, 1 ≤ i → i < n → tourF_R n s r (C' i) ∧ tourF_R n s r (C'' i) ∧
      tourF_R n s r (C i) ∧ tourF_R n s r (D i) ∧ tourF_R n s r (D'' i) ∧ tourF_R n s r (D' i) ∧
      tourF_R n s r (E i) := by
    intro i hi1 hi2
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hI i hi2
    exact (tourF_layer hn hs hv hsub hi1 hi2 (tourF_endA_of a1 a3) (tourF_endB_of b1 b3)).2.2
  have h0 : tourF_R n s r (C 0) ∧ tourF_R n s r (C'' 0) ∧ tourF_R n s r (C' 0) := by
    obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hI 0 (by omega)
    have ha := tourF_endA_of a1 a3
    have hb := tourF_endB_of b1 b3
    obtain ⟨-, -, -, -, f1, -⟩ := tourF_fixed1 (n := n) (i := 0) (by omega)
    have g1 := tourF_mem_fixed (s := s) f1
    by_cases hc : s .C0 = 0
    · have c0 := tourF_st hn hsub (q := C 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) ha
      have c1 := tourF_st hn hsub (q := C' 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) hb
      exact ⟨c0, tourF_st hn hsub g1 c0, c1⟩
    · have c0 := tourF_st hn hsub (q := C 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) hb
      have c1 := tourF_st hn hsub (q := C' 0) (by rw [Sym2.eq_swap]; exact tourF_mem_F0 (by simp [pairsF0, hc])) ha
      exact ⟨c0, tourF_st hn hsub g1 c0, c1⟩
  obtain ⟨k, i⟩ := p
  cases k <;> simp only [IsVertex, decide_eq_true_eq] at hp
  · exact (hI i hp).1.1
  · exact (hI i hp).1.2.1
  · exact (hI i hp).1.2.2
  · exact (hI i hp).2.1
  · exact (hI i hp).2.2.1
  · exact (hI i hp).2.2.2
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.1
    rcases Nat.lt_or_ge i n with h2 | h2
    · exact (hL i h1 h2).2.2.1
    · rwa [show i = n by omega]
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.2.1
    · exact (hL i h1 hp).2.1
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact h0.2.2
    · exact (hL i h1 hp).1
  · exact (hL i hp.1 hp.2).2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.2.1
  · exact (hL i hp.1 hp.2).2.2.2.2.2.2

lemma tourF_Cn_mem (n : ℕ) : C n ∈ vertices n := by
  rw [mem_vertices_iff]; simp [IsVertex]

/-- A valid assignment determines a tour of `G_n`. -/
theorem tourOf_isTour (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : IsTourOf (G n) (tourOf n s) := by
  haveI : Nonempty (Vtx n) := ⟨⟨C n, tourF_Cn_mem n⟩⟩
  have hsub := tourF_sub hn hs hv
  refine isTourOf_of hsub (tourF_deg hn hs hv) ?_
  let r : Vtx n := ⟨C n, tourF_Cn_mem n⟩
  have hr : tourF_R n s r (C n) := ⟨tourF_Cn_mem n, SimpleGraph.Reachable.refl _⟩
  have hall : ∀ v : Vtx n, (SimpleGraph.fromEdgeSet
      ((tourOf n s : Finset (Sym2 (Vtx n))) : Set (Sym2 (Vtx n)))).Reachable r v := by
    intro v
    obtain ⟨_, h⟩ := tourF_all hn hs hv hsub r hr v.1 (mem_vertices_iff.1 v.2)
    exact h
  intro v w
  exact (hall v).symm.trans (hall w)

/-- The edge set determined by a valid assignment has `13 n - 3` edges. -/
theorem tourOf_card (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : (tourOf n s).card = 13 * n - 3 := by
  rw [(tourOf_isTour n hn s hs hv).card_eq, card_Vtx n hn]

end TwoOptAllExp.TSP

namespace TwoOptAllExp.TSP
open Pt

theorem bas_range'_ex {n : ℕ} (P : ℕ → Prop) :
    (∃ a, (∃ i < n - 1, a = 1 + 1 * i) ∧ P a) ↔ ∃ j, 1 ≤ j ∧ j < n ∧ P j := by
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, h⟩; exact ⟨1 + 1 * i, by omega, by omega, h⟩
  · rintro ⟨j, h1, h2, h⟩; exact ⟨j, ⟨j - 1, by omega, by omega⟩, h⟩

theorem bas_mem_SE {n : ℕ} {s : Var → ℕ} {x : Sym2 Pt} :
    x ∈ stateEdges n s ↔ (∃ j, j < n ∧ (x = s(A j, A'' j) ∨ x = s(A'' j, A' j) ∨ x = s(B j, B'' j) ∨
        x = s(B'' j, B' j) ∨ x = s(C j, C'' j) ∨ x = s(C'' j, C' j))) ∨
      (∃ j, 1 ≤ j ∧ j < n ∧ (x = s(D j, D'' j) ∨ x = s(D'' j, D' j))) ∨
      x ∈ pairsF0 s ∨ (∃ j, 1 ≤ j ∧ j < n ∧ (x ∈ pairsUpper s j ∨ x ∈ pairsLower s j)) ∨
      x = s(C n, endX s n) ∨ x = s(C n, endY s n) := by
  simp only [stateEdges, fixedEdges, List.mem_toFinset, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_range', List.mem_cons, List.mem_nil_iff, or_false]
  rw [bas_range'_ex, bas_range'_ex]
  simp only [or_assoc]

theorem bas_lv_idx {n i : ℕ} {w : Pt} (hw : w ∈ layerVerts n i) : w.2 ≤ i := by
  unfold layerVerts at hw
  split_ifs at hw <;>
    simp only [ifaceA, ifaceB, ifaceX, ifaceY, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw <;> (repeat' rcases hw with hw | hw) <;> simp <;> omega

theorem bas_A_out {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} {i : ℕ} (hi : i < n) (hA : s (.A i) < 2) :
    (∃ w ∈ layerVerts n i \ ifaceA i, s(A i, w) ∈ stateEdges n s) ↔ s (.A i) = 0 := by
  constructor
  · rintro ⟨w, hw, he⟩
    by_contra hne
    have h1 : s (.A i) = 1 := by omega
    rw [Finset.mem_sdiff] at hw
    have hidx := bas_lv_idx hw.1
    have hnA := hw.2
    obtain ⟨k, j'⟩ := w
    simp only [ifaceA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnA
    simp only at hidx
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
    all_goals (try omega)
    all_goals (repeat' rcases h with h | h)
    all_goals (casesm* _ ∧ _)
    all_goals (try subst_vars)
    all_goals (try omega)
    all_goals (try simp_all)
    all_goals (try omega)
  · intro h0
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hmem : ∀ x ∈ pairsF0 s, x ∈ stateEdges n s := fun x hx =>
        bas_mem_SE.mpr (Or.inr (Or.inr (Or.inl hx)))
      unfold pairsF0 at hmem
      split_ifs at hmem
      · exact ⟨C 0, by simp [layerVerts, ifaceA, ifaceB],
          hmem _ (by simp [endA, h0, Sym2.eq_swap])⟩
      · exact ⟨C' 0, by simp [layerVerts, ifaceA, ifaceB],
          hmem _ (by simp [endA, h0, Sym2.eq_swap])⟩
    · have hmem : ∀ x ∈ pairsUpper s i, x ∈ stateEdges n s := fun x hx =>
        bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi0, hi, Or.inl hx⟩))))
      have hi' : i ≠ 0 := by omega
      unfold pairsUpper at hmem
      split at hmem
      · refine ⟨endX s i, ?_, hmem _ (by simp [endA, h0, Sym2.eq_swap])⟩
        unfold endX; split_ifs <;> simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY] <;> omega
      · exact ⟨D i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endA, h0])⟩
      · exact ⟨C' i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endA, h0, Sym2.eq_swap])⟩

theorem bas_B_out {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} {i : ℕ} (hi : i < n) (hB : s (.B i) < 2) :
    (∃ w ∈ layerVerts n i \ ifaceB i, s(B i, w) ∈ stateEdges n s) ↔ s (.B i) = 0 := by
  constructor
  · rintro ⟨w, hw, he⟩
    by_contra hne
    have h1 : s (.B i) = 1 := by omega
    rw [Finset.mem_sdiff] at hw
    have hidx := bas_lv_idx hw.1
    have hnA := hw.2
    obtain ⟨k, j'⟩ := w
    simp only [ifaceB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnA
    simp only at hidx
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
    all_goals (try omega)
    all_goals (repeat' rcases h with h | h)
    all_goals (casesm* _ ∧ _)
    all_goals (try subst_vars)
    all_goals (try omega)
    all_goals (try simp_all)
    all_goals (try omega)
  · intro h0
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hmem : ∀ x ∈ pairsF0 s, x ∈ stateEdges n s := fun x hx =>
        bas_mem_SE.mpr (Or.inr (Or.inr (Or.inl hx)))
      unfold pairsF0 at hmem
      split_ifs at hmem
      · exact ⟨C' 0, by simp [layerVerts, ifaceA, ifaceB],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
      · exact ⟨C 0, by simp [layerVerts, ifaceA, ifaceB],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
    · have hmem : ∀ x ∈ pairsLower s i, x ∈ stateEdges n s := fun x hx =>
        bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi0, hi, Or.inr hx⟩))))
      have hi' : i ≠ 0 := by omega
      unfold pairsLower at hmem
      split at hmem
      · exact ⟨E i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
      · exact ⟨E i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
      · refine ⟨endY s i, ?_, hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
        unfold endY; split_ifs <;> simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY] <;> omega
      · exact ⟨D' i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩
      · exact ⟨C i, by simp [layerVerts, hi', hi, ifaceA, ifaceB, ifaceX, ifaceY],
          hmem _ (by simp [endB, h0, Sym2.eq_swap])⟩

theorem bas_C0_out {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ} (hC : s .C0 < 2) :
    (s(C 0, A 0) ∈ stateEdges n s ∨ s(C 0, A' 0) ∈ stateEdges n s) ↔ s .C0 = 0 := by
  constructor
  · intro hor
    by_contra hne
    have h1 : s .C0 = 1 := by omega
    rcases hor with he | he
    all_goals (
      rw [bas_mem_SE] at he
      rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
      all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
      all_goals (repeat' split at h)
      all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
      all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
      all_goals (try omega)
      all_goals (repeat' rcases h with h | h)
      all_goals (casesm* _ ∧ _)
      all_goals (try subst_vars)
      all_goals (try omega)
      all_goals (try simp_all)
      all_goals (try omega)
)
  · intro h0
    have hmem : ∀ x ∈ pairsF0 s, x ∈ stateEdges n s := fun x hx =>
      bas_mem_SE.mpr (Or.inr (Or.inr (Or.inl hx)))
    have hm := hmem (s(C 0, endA s 0)) (by simp [pairsF0, h0])
    unfold endA at hm
    split_ifs at hm
    · exact Or.inl hm
    · exact Or.inr hm

theorem bas_D0 {n : ℕ} {s : Var → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    s(D i, C' i) ∈ stateEdges n s ↔ s (.D i) = 0 := by
  constructor
  · intro he
    by_contra hne
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
    all_goals (try omega)
    all_goals (repeat' rcases h with h | h)
    all_goals (casesm* _ ∧ _)
    all_goals (try subst_vars)
    all_goals (try omega)
    all_goals (try simp_all)
    all_goals (try omega)
  · intro h0
    exact bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi, Or.inl (by simp [pairsUpper, h0])⟩))))

theorem bas_D1 {n : ℕ} {s : Var → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    (s(D i, A i) ∈ stateEdges n s ∨ s(D i, A' i) ∈ stateEdges n s) ↔ s (.D i) = 1 := by
  constructor
  · intro hor
    by_contra hne
    rcases hor with he | he
    all_goals (
      rw [bas_mem_SE] at he
      rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
      all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
      all_goals (repeat' split at h)
      all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
      all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
      all_goals (try omega)
      all_goals (repeat' rcases h with h | h)
      all_goals (casesm* _ ∧ _)
      all_goals (try subst_vars)
      all_goals (try omega)
      all_goals (try simp_all)
      all_goals (try omega)
)
  · intro h0
    have hm : s(D i, endA s i) ∈ stateEdges n s :=
      bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi, Or.inl (by simp [pairsUpper, h0])⟩))))
    unfold endA at hm
    split_ifs at hm
    · exact Or.inl hm
    · exact Or.inr hm

theorem bas_EC {n : ℕ} {s : Var → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) (hE : s (.E i) < 5) :
    s(E i, C i) ∈ stateEdges n s ↔ (s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3) := by
  constructor
  · intro he
    by_contra hne
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
    all_goals (try omega)
    all_goals (repeat' rcases h with h | h)
    all_goals (casesm* _ ∧ _)
    all_goals (try subst_vars)
    all_goals (try omega)
    all_goals (try simp_all)
    all_goals (try omega)
  · intro h0
    have hmem : ∀ x ∈ pairsLower s i, x ∈ stateEdges n s := fun x hx =>
      bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi, Or.inr hx⟩))))
    apply hmem
    unfold pairsLower
    split <;> simp_all

theorem bas_ED {n : ℕ} {s : Var → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) (hE : s (.E i) < 5) :
    s(E i, D' i) ∈ stateEdges n s ↔ (s (.E i) = 0 ∨ s (.E i) = 2 ∨ s (.E i) = 4) := by
  constructor
  · intro he
    by_contra hne
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
    all_goals (try omega)
    all_goals (repeat' rcases h with h | h)
    all_goals (casesm* _ ∧ _)
    all_goals (try subst_vars)
    all_goals (try omega)
    all_goals (try simp_all)
    all_goals (try omega)
  · intro h0
    have hmem : ∀ x ∈ pairsLower s i, x ∈ stateEdges n s := fun x hx =>
      bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi, Or.inr hx⟩))))
    apply hmem
    unfold pairsLower
    split <;> simp_all <;> omega

theorem bas_EB {n : ℕ} {s : Var → ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) (hE : s (.E i) < 5) :
    (s(E i, B i) ∈ stateEdges n s ∨ s(E i, B' i) ∈ stateEdges n s) ↔
      (s (.E i) = 0 ∨ s (.E i) = 1) := by
  constructor
  · intro hor
    by_contra hne
    rcases hor with he | he
    all_goals (
      rw [bas_mem_SE] at he
      rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
      all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB] at h)
      all_goals (repeat' split at h)
      all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at h)
      all_goals (try simp only [Sym2.eq_iff, Prod.mk.injEq] at h)
      all_goals (try omega)
      all_goals (repeat' rcases h with h | h)
      all_goals (casesm* _ ∧ _)
      all_goals (try subst_vars)
      all_goals (try omega)
      all_goals (try simp_all)
      all_goals (try omega)
)
  · intro h0
    have hmem : ∀ x ∈ pairsLower s i, x ∈ stateEdges n s := fun x hx =>
      bas_mem_SE.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi, Or.inr hx⟩))))
    have hm : s(E i, endB s i) ∈ stateEdges n s := by
      apply hmem; unfold pairsLower; split <;> simp_all <;> omega
    unfold endB at hm
    split_ifs at hm
    · exact Or.inl hm
    · exact Or.inr hm

/-- The states of the edge set determined by any assignment are that assignment. -/
theorem statesOf_tourOf (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s) :
    statesOf n (tourOf n s) = s := by
  funext v
  have hR := raw_tourOf n hn s
  cases v with
  | A i =>
    simp only [statesOf, hR]
    by_cases hi : i < n
    · have hlt : s (.A i) < 2 := (hs (.A i)).1 hi
      rw [if_pos hi, interfaceState]
      by_cases h0 : s (.A i) = 0
      · rw [if_pos ((bas_A_out hn hi hlt).mpr h0), h0]
      · rw [if_neg (fun h => h0 ((bas_A_out hn hi hlt).mp h))]; omega
    · rw [if_neg hi]; exact ((hs (.A i)).2 hi).symm
  | B i =>
    simp only [statesOf, hR]
    by_cases hi : i < n
    · have hlt : s (.B i) < 2 := (hs (.B i)).1 hi
      rw [if_pos hi, interfaceState]
      by_cases h0 : s (.B i) = 0
      · rw [if_pos ((bas_B_out hn hi hlt).mpr h0), h0]
      · rw [if_neg (fun h => h0 ((bas_B_out hn hi hlt).mp h))]; omega
    · rw [if_neg hi]; exact ((hs (.B i)).2 hi).symm
  | C0 =>
    simp only [statesOf, hR]
    have hlt : s .C0 < 2 := (hs .C0).1 trivial
    by_cases h0 : s .C0 = 0
    · rw [if_pos ((bas_C0_out hn hlt).mpr h0), h0]
    · rw [if_neg (fun h => h0 ((bas_C0_out hn hlt).mp h))]; omega
  | D i =>
    simp only [statesOf, hR]
    by_cases hi : 1 ≤ i ∧ i < n
    · have hlt : s (.D i) < 3 := (hs (.D i)).1 hi
      rw [if_pos hi]
      by_cases h0 : s (.D i) = 0
      · rw [if_pos ((bas_D0 hi.1 hi.2).mpr h0), h0]
      · rw [if_neg (fun h => h0 ((bas_D0 hi.1 hi.2).mp h))]
        by_cases h1 : s (.D i) = 1
        · rw [if_pos ((bas_D1 hi.1 hi.2).mpr h1), h1]
        · rw [if_neg (fun h => h1 ((bas_D1 hi.1 hi.2).mp h))]; omega
    · rw [if_neg hi]; exact ((hs (.D i)).2 hi).symm
  | E i =>
    simp only [statesOf, hR]
    by_cases hi : 1 ≤ i ∧ i < n
    · have hlt : s (.E i) < 5 := (hs (.E i)).1 hi
      rw [if_pos hi]
      simp only [bas_EC hi.1 hi.2 hlt, bas_ED hi.1 hi.2 hlt, bas_EB hi.1 hi.2 hlt]
      have : s (.E i) = 0 ∨ s (.E i) = 1 ∨ s (.E i) = 2 ∨ s (.E i) = 3 ∨ s (.E i) = 4 := by omega
      rcases this with h | h | h | h | h <;> simp [h]
    · rw [if_neg hi]; exact ((hs (.E i)).2 hi).symm


theorem bas_tau0_list (n : ℕ) (hn : 1 ≤ n) (x : Sym2 Pt) :
    x ∈ (pathEdges tourPathF0 ++
      (List.range' 1 (n - 1)).flatMap
        (fun i => pathEdges (tourPathUpper i) ++ pathEdges (tourPathLower i)) ++
      pathEdges (tourPathFn n)) ↔ x ∈ stateEdges n (fun _ => 0) := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_range', pathEdges, tourPathF0,
    tourPathUpper, tourPathLower, tourPathFn, List.mem_cons, List.mem_nil_iff, or_false]
  rw [bas_range'_ex]
  constructor
  · rintro ((h | ⟨j, hj1, hj2, h | h⟩) | h)
    all_goals (repeat' rcases h with h | h)
    all_goals (try subst h)
    all_goals rw [bas_mem_SE]
    all_goals first
      | (left; refine ⟨0, ?_, ?_⟩; omega; simp; done)
      | (left; refine ⟨j, ?_, ?_⟩; omega; simp; done)
      | (left; refine ⟨j - 1, ?_, ?_⟩; omega; simp; done)
      | (left; refine ⟨n - 1, ?_, ?_⟩; omega; simp; done)
      | (right; left; refine ⟨j, ?_, ?_, ?_⟩; omega; omega; simp; done)
      | (right; right; left; simp [pairsF0, endA, endB]; done)
      | (right; right; right; left; refine ⟨j, ?_, ?_, ?_⟩; omega; omega; simp [pairsUpper, pairsLower, endX, endY, endA, endB]; done)
      | (right; right; right; right; simp [endX, endY]; done)
  · intro h
    rw [bas_mem_SE] at h
    rcases h with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      all_goals rcases Nat.lt_or_ge (j + 1) n with hjlt | hjge
      all_goals (repeat' rcases h with h | h)
      all_goals (try subst h)
      all_goals first
        | (exfalso; omega)
        | (left; left; simp; done)
        | (left; left; simp [hj0]; done)
        | (left; right; refine ⟨j, ?_, ?_, ?_⟩; omega; omega; simp; done)
        | (left; right; refine ⟨j + 1, ?_, ?_, ?_⟩; omega; omega; simp; done)
        | (right; simp; done)
        | (have hjn : j = n - 1 := by omega
           subst hjn; right; simp; done)
    all_goals (try simp only [pairsF0, pairsUpper, pairsLower, endX, endY, endA, endB, if_true, List.mem_cons, List.mem_nil_iff, or_false] at h)
    all_goals (repeat' rcases h with h | h)
    all_goals (try subst h)
    all_goals first
      | (exfalso; omega)
      | (left; left; simp; done)
      | (left; right; refine ⟨j, ?_, ?_, ?_⟩; omega; omega; simp; done)
      | (left; right; refine ⟨j + 1, ?_, ?_, ?_⟩; omega; omega; simp; done)
      | (right; simp; done)
      | (have hjn : j = n - 1 := by omega
         subst hjn; right; simp; done)

/-- The initial tour is the edge set of the all-zero assignment. -/
theorem tau0_eq (n : ℕ) (hn : 1 ≤ n) : tau0 n = tourOf n (fun _ => 0) :=
  congrArg (lift n) (Finset.ext fun x => List.mem_toFinset.trans (bas_tau0_list n hn x))

end TwoOptAllExp.TSP

namespace TwoOptAllExp.TSP
open Pt

def l9F_last : Pt → List Pt → Pt
  | a, [] => a
  | _, b :: t => l9F_last b t

def l9F_other (cur : Pt) (e : Sym2 Pt) : Option Pt :=
  Sym2.lift ⟨fun a b => if a = cur then some b else if b = cur then some a else none, by
    intro a b; dsimp only; split_ifs <;> simp_all⟩ e

def l9F_next (L : List (Sym2 Pt)) (prev cur : Pt) : Option Pt :=
  L.findSome? (fun e => match l9F_other cur e with
    | some w => if w = prev then none else some w
    | none => none)

def l9F_tr (L : List (Sym2 Pt)) : ℕ → Pt → Pt → List Pt
  | 0, _, _ => []
  | f + 1, prev, cur => match l9F_next L prev cur with
    | none => []
    | some nx => nx :: l9F_tr L f cur nx

def l9F_fixA (j : ℕ) : List (Sym2 Pt) :=
  [s(A j, A'' j), s(A'' j, A' j), s(B j, B'' j), s(B'' j, B' j)]

def l9F_Lmid (s : Var → ℕ) (i : ℕ) : List (Sym2 Pt) :=
  l9F_fixA (i - 1) ++ l9F_fixA i ++ [s(C i, C'' i), s(C'' i, C' i), s(D i, D'' i), s(D'' i, D' i)] ++
    pairsUpper s i ++ pairsLower s i

def l9F_L0 (s : Var → ℕ) : List (Sym2 Pt) :=
  l9F_fixA 0 ++ [s(C 0, C'' 0), s(C'' 0, C' 0)] ++ pairsF0 s

def l9F_Ltop (s : Var → ℕ) (n : ℕ) : List (Sym2 Pt) :=
  l9F_fixA (n - 1) ++ [s(C n, endX s n), s(C n, endY s n)]

def l9F_mk (c a0 b0 a1 b1 d e : ℕ) : Var → ℕ
  | .A i => if i = 0 then a0 else a1
  | .B i => if i = 0 then b0 else b1
  | .C0 => c
  | .D _ => d
  | .E _ => e

abbrev l9F_okMid (L : List (Sym2 Pt)) (x y : Pt) (t1 t2 : List Pt) : Prop :=
  (x :: t1).Nodup ∧ (y :: t2).Nodup ∧ (∀ p ∈ x :: t1, p ∉ y :: t2) ∧
  (∀ p ∈ (x :: t1) ++ (y :: t2), p ∈ layerVerts 2 1) ∧
  (∀ p ∈ layerVerts 2 1, p ∈ (x :: t1) ++ (y :: t2)) ∧
  (∀ e ∈ pathEdges (x :: t1) ++ pathEdges (y :: t2), e ∈ L) ∧
  (∀ e ∈ L, e ∈ pathEdges (x :: t1) ++ pathEdges (y :: t2)) ∧
  x ∈ ifaceX 1 ∧ y ∈ ifaceY 1 ∧
  ((l9F_last x t1 ∈ ifaceA 1 ∧ l9F_last y t2 ∈ ifaceB 1) ∨
    (l9F_last x t1 ∈ ifaceB 1 ∧ l9F_last y t2 ∈ ifaceA 1))

def l9F_chkMid (L : List (Sym2 Pt)) (x y : Pt) : Prop :=
  l9F_okMid L x y (l9F_tr L 30 x x) (l9F_tr L 30 y y)

instance l9F_decMid (L : List (Sym2 Pt)) (x y : Pt) : Decidable (l9F_chkMid L x y) :=
  inferInstanceAs (Decidable (l9F_okMid L x y (l9F_tr L 30 x x) (l9F_tr L 30 y y)))

abbrev l9F_okOne (V : Finset Pt) (I J : Finset Pt) (L : List (Sym2 Pt)) (x : Pt) (t : List Pt) : Prop :=
  (x :: t).Nodup ∧ (∀ p ∈ x :: t, p ∈ V) ∧ (∀ p ∈ V, p ∈ x :: t) ∧
  (∀ e ∈ pathEdges (x :: t), e ∈ L) ∧ (∀ e ∈ L, e ∈ pathEdges (x :: t)) ∧
  x ∈ I ∧ l9F_last x t ∈ J

abbrev l9F_chkOne (V I J : Finset Pt) (L : List (Sym2 Pt)) (x : Pt) : Prop :=
  l9F_okOne V I J L x (l9F_tr L 30 x x)

def l9F_vl (a1 b0 b1 d e : ℕ) : Prop :=
  (d, e) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ)) ∧
    (d ≠ 2 ∨ a1 = 0) ∧ (e ≠ 2 ∨ b0 ≠ 1 ∨ b1 ≠ 0) ∧ ((e ≠ 3 ∧ e ≠ 4) ∨ b1 = 1)

instance l9F_decVl (a1 b0 b1 d e : ℕ) : Decidable (l9F_vl a1 b0 b1 d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def l9F_x0 (a : ℕ) : Pt := if a = 0 then A 0 else A' 0
def l9F_y0 (b : ℕ) : Pt := if b = 0 then B 0 else B' 0

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4000

theorem l9F_mem_raw {n : ℕ} {H : Finset (Sym2 (Vtx n))} {u v : Pt} (h : s(u, v) ∈ raw H) :
    ∃ x y : Vtx n, x.1 = u ∧ y.1 = v ∧ s(x, y) ∈ H := by
  unfold raw at h
  rw [Finset.mem_image] at h
  obtain ⟨e, he, hm⟩ := h
  induction e using Sym2.ind with
  | h x y =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, h1, h2, he⟩
    · exact ⟨y, x, h2, h1, by rw [Sym2.eq_swap]; exact he⟩

theorem l9F_local_top : ∀ a0 < 2, ∀ b0 < 2,
    l9F_chkOne (layerVerts 1 1) (ifaceX 1) (ifaceY 1)
      (l9F_Ltop (l9F_mk 0 a0 b0 0 0 0 0) 1) (l9F_x0 a0) := by
  decide +kernel

theorem l9F_local_0 : ∀ c < 2, ∀ a0 < 2, ∀ b0 < 2,
    l9F_chkOne (layerVerts 1 0) (ifaceA 0) (ifaceB 0)
      (l9F_L0 (l9F_mk c a0 b0 0 0 0 0)) (if a0 = 0 then A' 0 else A 0) := by
  decide +kernel

theorem l9F_local_mid : ∀ a0 < 2, ∀ b0 < 2, ∀ a1 < 2, ∀ b1 < 2, ∀ d < 3, ∀ e < 5,
    l9F_vl a1 b0 b1 d e →
    l9F_chkMid (l9F_Lmid (l9F_mk 0 a0 b0 a1 b1 d e) 1) (l9F_x0 a0) (l9F_y0 b0) := by
  decide +kernel


/-! ### Generic: a vertex list gives a path -/

theorem l9F_pe_cons (a b : Pt) (t : List Pt) : pathEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: t) := rfl

theorem l9F_walk : ∀ (t : List Pt) (a : Pt), (a :: t).Nodup →
    ∃ p : (SimpleGraph.fromEdgeSet (((pathEdges (a :: t)).toFinset : Finset (Sym2 Pt)) :
      Set (Sym2 Pt))).Walk a (l9F_last a t), p.support = a :: t ∧ p.edges = pathEdges (a :: t)
  | [], a, _ => ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | b :: t, a, h => by
    obtain ⟨p, hs, he⟩ := l9F_walk t b (List.nodup_cons.1 h).2
    have hab : a ≠ b := by
      intro e; subst e; simp at h
    have hle : SimpleGraph.fromEdgeSet (((pathEdges (b :: t)).toFinset : Finset (Sym2 Pt)) : Set (Sym2 Pt)) ≤
        SimpleGraph.fromEdgeSet (((pathEdges (a :: b :: t)).toFinset : Finset (Sym2 Pt)) : Set (Sym2 Pt)) := by
      apply SimpleGraph.fromEdgeSet_mono
      intro e he
      simp only [Finset.mem_coe, List.mem_toFinset, l9F_pe_cons, List.mem_cons] at he ⊢
      exact Or.inr he
    have hadj : (SimpleGraph.fromEdgeSet (((pathEdges (a :: b :: t)).toFinset : Finset (Sym2 Pt)) :
        Set (Sym2 Pt))).Adj a b := by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hab⟩
      simp [l9F_pe_cons]
    show ∃ q : (SimpleGraph.fromEdgeSet (((pathEdges (a :: b :: t)).toFinset : Finset (Sym2 Pt)) :
      Set (Sym2 Pt))).Walk a (l9F_last b t), q.support = a :: b :: t ∧ q.edges = pathEdges (a :: b :: t)
    refine ⟨SimpleGraph.Walk.cons hadj (p.mapLe hle), ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_mapLe_eq_support, hs]
    · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_mapLe_eq_edges, he, l9F_pe_cons]

theorem l9F_isPathOn (a : Pt) (t : List Pt) (h : (a :: t).Nodup) :
    IsPathOn (a :: t).toFinset (pathEdges (a :: t)).toFinset a (l9F_last a t) := by
  obtain ⟨p, hs, he⟩ := l9F_walk t a h
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hs]; exact h
  · rw [hs]
  · rw [he]

theorem l9F_pe_map (f : Pt → Pt) : ∀ l : List Pt, pathEdges (l.map f) = (pathEdges l).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [List.map_cons, List.map_cons, l9F_pe_cons, l9F_pe_cons, List.map_cons, ← List.map_cons,
      l9F_pe_map f (b :: t)]
    simp

theorem l9F_last_map (f : Pt → Pt) : ∀ (t : List Pt) (a : Pt), l9F_last (f a) (t.map f) = f (l9F_last a t)
  | [], _ => rfl
  | b :: t, _ => by simp only [List.map_cons, l9F_last]; exact l9F_last_map f t b

/-! ### Shift and layer membership -/

def l9F_sh (c : ℕ) : Pt → Pt
  | (k, j) => (k, j + c)

theorem l9F_sh_inj (c : ℕ) : Function.Injective (l9F_sh c) := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  simp only [l9F_sh, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : j = j' := by omega
  subst this; rfl

theorem l9F_memLV_mid {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) (k : Kind) (j : ℕ) :
    (k, j) ∈ layerVerts n i ↔
      ((k = Kind.A ∨ k = Kind.A2 ∨ k = Kind.A1 ∨ k = Kind.B ∨ k = Kind.B2 ∨ k = Kind.B1) ∧
        (j = i - 1 ∨ j = i)) ∨
      ((k = Kind.C ∨ k = Kind.C2 ∨ k = Kind.C1 ∨ k = Kind.D ∨ k = Kind.D2 ∨ k = Kind.D1 ∨
        k = Kind.E) ∧ j = i) := by
  have h0 : i ≠ 0 := by omega
  simp only [layerVerts, h0, h2, if_false, if_true, ifaceX, ifaceY, ifaceA, ifaceB,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases k <;> simp

theorem l9F_memLV_0 (n : ℕ) (k : Kind) (j : ℕ) :
    (k, j) ∈ layerVerts n 0 ↔
      ((k = Kind.A ∨ k = Kind.A2 ∨ k = Kind.A1 ∨ k = Kind.B ∨ k = Kind.B2 ∨ k = Kind.B1 ∨
        k = Kind.C ∨ k = Kind.C2 ∨ k = Kind.C1) ∧ j = 0) := by
  simp only [layerVerts, if_true, ifaceA, ifaceB,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases k <;> simp

theorem l9F_memLV_top {n : ℕ} (hn : 1 ≤ n) (k : Kind) (j : ℕ) :
    (k, j) ∈ layerVerts n n ↔
      ((k = Kind.A ∨ k = Kind.A2 ∨ k = Kind.A1 ∨ k = Kind.B ∨ k = Kind.B2 ∨ k = Kind.B1) ∧
        j = n - 1) ∨ (k = Kind.C ∧ j = n) := by
  have h0 : n ≠ 0 := by omega
  simp only [layerVerts, h0, lt_irrefl, if_false, ifaceX, ifaceY,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases k <;> simp


/-! ### The restriction of `stateEdges` to a layer -/

theorem l9F_ends {S : Finset Pt} {p q : Pt} (h : ∀ a ∈ s(p, q), a ∈ S) : p ∈ S ∧ q ∈ S :=
  ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _)⟩

theorem l9F_pair_in {S : Finset Pt} {p q : Pt} (hp : p ∈ S) (hq : q ∈ S) :
    ∀ a ∈ s(p, q), a ∈ S := by
  intro a ha; rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption

section Mid
variable {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) {s : Var → ℕ}
include h1 h2

theorem l9F_up_kill_mid {j : ℕ} (hj : 1 ≤ j) {e : Sym2 Pt} (he : e ∈ pairsUpper s j)
    (hv : ∀ a ∈ e, a ∈ layerVerts n i) : j = i := by
  have hM := l9F_memLV_mid h1 h2
  unfold pairsUpper at he
  split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
    (try simp only [endX, endA] at hp hq) <;> (try split_ifs at hp hq) <;>
    (try simp [hM] at hp hq) <;> omega

theorem l9F_lo_kill_mid {j : ℕ} (hj : 1 ≤ j) {e : Sym2 Pt} (he : e ∈ pairsLower s j)
    (hv : ∀ a ∈ e, a ∈ layerVerts n i) : j = i := by
  have hM := l9F_memLV_mid h1 h2
  unfold pairsLower at he
  split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
    (try simp only [endY, endB] at hp hq) <;> (try split_ifs at hp hq) <;>
    (try simp [hM] at hp hq) <;> omega

theorem l9F_F0_kill_mid {e : Sym2 Pt} (he : e ∈ pairsF0 s)
    (hv : ∀ a ∈ e, a ∈ layerVerts n i) : False := by
  have hM := l9F_memLV_mid h1 h2
  unfold pairsF0 at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> obtain ⟨hp, -⟩ := l9F_ends hv <;> simp [hM] at hp <;> omega

theorem l9F_up_in_mid {e : Sym2 Pt} (he : e ∈ pairsUpper s i) : ∀ a ∈ e, a ∈ layerVerts n i := by
  have hM := l9F_memLV_mid h1 h2
  unfold pairsUpper at he
  split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> apply l9F_pair_in <;> (try simp only [endX, endA]) <;>
    (try split_ifs) <;> simp [hM]

theorem l9F_lo_in_mid {e : Sym2 Pt} (he : e ∈ pairsLower s i) : ∀ a ∈ e, a ∈ layerVerts n i := by
  have hM := l9F_memLV_mid h1 h2
  unfold pairsLower at he
  split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> apply l9F_pair_in <;> (try simp only [endY, endB]) <;>
    (try split_ifs) <;> simp [hM]

theorem l9F_LR_mid : stateEdges n s ∩ (layerVerts n i).sym2 = (l9F_Lmid s i).toFinset := by
  have hM := l9F_memLV_mid h1 h2
  ext e
  simp only [Finset.mem_inter, Finset.mem_sym2_iff, List.mem_toFinset]
  constructor
  · rintro ⟨he, hv⟩
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        simp [hM] at hp hq <;>
        first
        | (rcases hp with rfl | rfl <;> simp [l9F_Lmid, l9F_fixA])
        | (subst hp; simp [l9F_Lmid, l9F_fixA])
    · rcases h with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;> simp [hM] at hp hq <;>
        subst hp <;> simp [l9F_Lmid]
    · exact (l9F_F0_kill_mid h1 h2 h hv).elim
    · obtain rfl := l9F_up_kill_mid h1 h2 hj1 h hv
      simp [l9F_Lmid, h]
    · obtain rfl := l9F_lo_kill_mid h1 h2 hj1 h hv
      simp [l9F_Lmid, h]
    · subst h; obtain ⟨hp, -⟩ := l9F_ends hv; simp [hM] at hp; omega
    · subst h; obtain ⟨hp, -⟩ := l9F_ends hv; simp [hM] at hp; omega
  · intro h
    simp only [l9F_Lmid, l9F_fixA, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (((h | h) | h) | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨i - 1, by omega, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨i, h2, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨i, h2, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
      · exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨i, h2, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
      · exact ⟨by rw [bas_mem_SE]; exact Or.inr (Or.inl ⟨i, h1, h2, by simp⟩),
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
      · exact ⟨by rw [bas_mem_SE]; exact Or.inr (Or.inl ⟨i, h1, h2, by simp⟩),
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · exact ⟨tourF_mem_up h1 h2 h, l9F_up_in_mid h1 h2 h⟩
    · exact ⟨tourF_mem_lo h1 h2 h, l9F_lo_in_mid h1 h2 h⟩

end Mid

section Zero
variable {n : ℕ} (hn : 1 ≤ n) {s : Var → ℕ}
include hn

theorem l9F_LR_0 : stateEdges n s ∩ (layerVerts n 0).sym2 = (l9F_L0 s).toFinset := by
  have hM := l9F_memLV_0 n
  ext e
  simp only [Finset.mem_inter, Finset.mem_sym2_iff, List.mem_toFinset]
  constructor
  · rintro ⟨he, hv⟩
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        simp [hM] at hp hq <;> subst hp <;> simp [l9F_L0, l9F_fixA]
    · rcases h with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;> simp [hM] at hp hq
    · simp [l9F_L0, h]
    · exfalso
      unfold pairsUpper at h
      split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        (try simp only [endX, endA] at hp hq) <;> (try split_ifs at hp hq) <;>
        (try simp [hM] at hp hq) <;> omega
    · exfalso
      unfold pairsLower at h
      split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        (try simp only [endY, endB] at hp hq) <;> (try split_ifs at hp hq) <;>
        (try simp [hM] at hp hq) <;> omega
    · subst h; obtain ⟨hp, -⟩ := l9F_ends hv; simp [hM] at hp; omega
    · subst h; obtain ⟨hp, -⟩ := l9F_ends hv; simp [hM] at hp; omega
  · intro h
    simp only [l9F_L0, l9F_fixA, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (h | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨0, hn, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · rcases h with rfl | rfl <;>
        exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨0, hn, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · refine ⟨tourF_mem_F0 h, ?_⟩
      unfold pairsF0 at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> apply l9F_pair_in <;> (try simp only [endA, endB]) <;>
        (try split_ifs) <;> simp [hM]

theorem l9F_LR_top : stateEdges n s ∩ (layerVerts n n).sym2 = (l9F_Ltop s n).toFinset := by
  have hM := l9F_memLV_top hn
  ext e
  simp only [Finset.mem_inter, Finset.mem_sym2_iff, List.mem_toFinset]
  constructor
  · rintro ⟨he, hv⟩
    rw [bas_mem_SE] at he
    rcases he with ⟨j, hj, h⟩ | ⟨j, hj1, hj2, h⟩ | h | ⟨j, hj1, hj2, h | h⟩ | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        simp [hM] at hp hq <;> (try omega) <;> subst hp <;> simp [l9F_Ltop, l9F_fixA]
    · rcases h with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;> simp [hM] at hp hq
    · exfalso
      unfold pairsF0 at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> obtain ⟨hp, -⟩ := l9F_ends hv <;> simp [hM] at hp <;> omega
    · exfalso
      unfold pairsUpper at h
      split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        (try simp only [endX, endA] at hp hq) <;> (try split_ifs at hp hq) <;>
        (try simp [hM] at hp hq) <;> omega
    · exfalso
      unfold pairsLower at h
      split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl | rfl <;> obtain ⟨hp, hq⟩ := l9F_ends hv <;>
        (try simp only [endY, endB] at hp hq) <;> (try split_ifs at hp hq) <;>
        (try simp [hM] at hp hq) <;> omega
    · subst h; simp [l9F_Ltop]
    · subst h; simp [l9F_Ltop]
  · intro h
    simp only [l9F_Ltop, l9F_fixA, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h
    · rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨by rw [bas_mem_SE]; exact Or.inl ⟨n - 1, by omega, by simp⟩,
          l9F_pair_in (by simp [hM]) (by simp [hM])⟩
    · rcases h with rfl | rfl
      · refine ⟨tourF_mem_topX, l9F_pair_in (by simp [hM]) ?_⟩
        simp only [endX]; split_ifs <;> simp [hM]
      · refine ⟨tourF_mem_topY, l9F_pair_in (by simp [hM]) ?_⟩
        simp only [endY]; split_ifs <;> simp [hM]

end Zero


/-! ### Shifting the local model -/

theorem l9F_mk_D (c a0 b0 a1 b1 d e j : ℕ) : l9F_mk c a0 b0 a1 b1 d e (.D j) = d := rfl
theorem l9F_mk_E (c a0 b0 a1 b1 d e j : ℕ) : l9F_mk c a0 b0 a1 b1 d e (.E j) = e := rfl

section Shift
variable {i : ℕ} (h1 : 1 ≤ i) (s : Var → ℕ) (c a0 b0 a1 b1 d e : ℕ)
include h1

omit h1 in
theorem l9F_sh_endX (ha : a0 = s (.A (i - 1))) :
    l9F_sh (i - 1) (endX (l9F_mk c a0 b0 a1 b1 d e) 1) = endX s i := by
  subst ha
  simp only [endX, l9F_mk, Nat.sub_self, ↓reduceIte]
  split_ifs <;> simp [l9F_sh]

omit h1 in
theorem l9F_sh_endY (hb : b0 = s (.B (i - 1))) :
    l9F_sh (i - 1) (endY (l9F_mk c a0 b0 a1 b1 d e) 1) = endY s i := by
  subst hb
  simp only [endY, l9F_mk, Nat.sub_self, ↓reduceIte]
  split_ifs <;> simp [l9F_sh]

theorem l9F_sh_endA (ha : a1 = s (.A i)) :
    l9F_sh (i - 1) (endA (l9F_mk c a0 b0 a1 b1 d e) 1) = endA s i := by
  have hsh : 1 + (i - 1) = i := by omega
  subst ha
  simp only [endA, l9F_mk, one_ne_zero, ↓reduceIte]
  split_ifs <;> simp [l9F_sh, hsh]

theorem l9F_sh_endB (hb : b1 = s (.B i)) :
    l9F_sh (i - 1) (endB (l9F_mk c a0 b0 a1 b1 d e) 1) = endB s i := by
  have hsh : 1 + (i - 1) = i := by omega
  subst hb
  simp only [endB, l9F_mk, one_ne_zero, ↓reduceIte]
  split_ifs <;> simp [l9F_sh, hsh]

theorem l9F_up_map (ha0 : a0 = s (.A (i - 1))) (ha1 : a1 = s (.A i)) (hd : d = s (.D i))
    (hd3 : d < 3) :
    (pairsUpper (l9F_mk c a0 b0 a1 b1 d e) 1).map (Sym2.map (l9F_sh (i - 1))) = pairsUpper s i := by
  have hsh : 1 + (i - 1) = i := by omega
  have hX := l9F_sh_endX s c a0 b0 a1 b1 d e ha0
  have hA := l9F_sh_endA h1 s c a0 b0 a1 b1 d e ha1
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;>
    simp only [pairsUpper, ← hd, l9F_mk_D, List.map_cons, List.map_nil, Sym2.map_mk, hX,
      hA] <;> simp [l9F_sh, hsh]

theorem l9F_lo_map (hb0 : b0 = s (.B (i - 1))) (hb1 : b1 = s (.B i)) (he : e = s (.E i))
    (he5 : e < 5) :
    (pairsLower (l9F_mk c a0 b0 a1 b1 d e) 1).map (Sym2.map (l9F_sh (i - 1))) = pairsLower s i := by
  have hsh : 1 + (i - 1) = i := by omega
  have hY := l9F_sh_endY s c a0 b0 a1 b1 d e hb0
  have hB := l9F_sh_endB h1 s c a0 b0 a1 b1 d e hb1
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pairsLower, ← he, l9F_mk_E, List.map_cons, List.map_nil, Sym2.map_mk, hY,
      hB] <;> simp [l9F_sh, hsh]

theorem l9F_mid_map (ha0 : a0 = s (.A (i - 1))) (hb0 : b0 = s (.B (i - 1))) (ha1 : a1 = s (.A i))
    (hb1 : b1 = s (.B i)) (hd : d = s (.D i)) (he : e = s (.E i)) (hd3 : d < 3) (he5 : e < 5) :
    (l9F_Lmid (l9F_mk c a0 b0 a1 b1 d e) 1).map (Sym2.map (l9F_sh (i - 1))) = l9F_Lmid s i := by
  have hsh : 1 + (i - 1) = i := by omega
  unfold l9F_Lmid
  rw [List.map_append, List.map_append, List.map_append, List.map_append,
    l9F_up_map h1 s c a0 b0 a1 b1 d e ha0 ha1 hd hd3, l9F_lo_map h1 s c a0 b0 a1 b1 d e hb0 hb1 he he5]
  simp [l9F_fixA, l9F_sh, hsh]

theorem l9F_top_map (ha0 : a0 = s (.A (i - 1))) (hb0 : b0 = s (.B (i - 1))) :
    (l9F_Ltop (l9F_mk c a0 b0 a1 b1 d e) 1).map (Sym2.map (l9F_sh (i - 1))) = l9F_Ltop s i := by
  have hsh : 1 + (i - 1) = i := by omega
  have hX := l9F_sh_endX s c a0 b0 a1 b1 d e ha0
  have hY := l9F_sh_endY s c a0 b0 a1 b1 d e hb0
  unfold l9F_Ltop
  rw [List.map_append]
  simp only [List.map_cons, List.map_nil, Sym2.map_mk, hX, hY]
  simp [l9F_fixA, l9F_sh, hsh]

omit h1 in
theorem l9F_sh_ifX (p : Pt) (h : p ∈ ifaceX 1) : l9F_sh (i - 1) p ∈ ifaceX i := by
  simp only [ifaceX, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp [l9F_sh]

omit h1 in
theorem l9F_sh_ifY (p : Pt) (h : p ∈ ifaceY 1) : l9F_sh (i - 1) p ∈ ifaceY i := by
  simp only [ifaceY, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp [l9F_sh]

theorem l9F_sh_ifA (p : Pt) (h : p ∈ ifaceA 1) : l9F_sh (i - 1) p ∈ ifaceA i := by
  have hsh : 1 + (i - 1) = i := by omega
  simp only [ifaceA, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp [l9F_sh, hsh]

theorem l9F_sh_ifB (p : Pt) (h : p ∈ ifaceB 1) : l9F_sh (i - 1) p ∈ ifaceB i := by
  have hsh : 1 + (i - 1) = i := by omega
  simp only [ifaceB, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp [l9F_sh, hsh]

end Shift

theorem l9F_L0_eq (s : Var → ℕ) :
    l9F_L0 s = l9F_L0 (l9F_mk (s .C0) (s (.A 0)) (s (.B 0)) 0 0 0 0) := by
  simp [l9F_L0, pairsF0, endA, endB, l9F_mk]

theorem l9F_LV_mid_sh {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) (a : Pt) :
    a ∈ layerVerts n i ↔ ∃ p ∈ layerVerts 2 1, l9F_sh (i - 1) p = a := by
  obtain ⟨k, j⟩ := a
  rw [l9F_memLV_mid h1 h2]
  constructor
  · intro h
    refine ⟨(k, j + 1 - i), ?_, ?_⟩
    · rw [l9F_memLV_mid (by norm_num) (by norm_num)]
      rcases h with ⟨hk, hj⟩ | ⟨hk, hj⟩
      · left; exact ⟨hk, by omega⟩
      · right; exact ⟨hk, by omega⟩
    · simp only [l9F_sh, Prod.mk.injEq, true_and]
      rcases h with ⟨-, hj⟩ | ⟨-, hj⟩ <;> omega
  · rintro ⟨⟨k', j'⟩, hp, he⟩
    simp only [l9F_sh, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [l9F_memLV_mid (by norm_num) (by norm_num)] at hp
    rcases hp with ⟨hk, hj⟩ | ⟨hk, hj⟩
    · left; exact ⟨hk, by omega⟩
    · right; exact ⟨hk, by omega⟩

theorem l9F_LV_top_sh {n : ℕ} (hn : 1 ≤ n) (a : Pt) :
    a ∈ layerVerts n n ↔ ∃ p ∈ layerVerts 1 1, l9F_sh (n - 1) p = a := by
  obtain ⟨k, j⟩ := a
  rw [l9F_memLV_top hn]
  constructor
  · intro h
    refine ⟨(k, j + 1 - n), ?_, ?_⟩
    · rw [l9F_memLV_top (by norm_num)]
      rcases h with ⟨hk, hj⟩ | ⟨hk, hj⟩
      · left; exact ⟨hk, by omega⟩
      · right; exact ⟨hk, by omega⟩
    · simp only [l9F_sh, Prod.mk.injEq, true_and]
      rcases h with ⟨-, hj⟩ | ⟨-, hj⟩ <;> omega
  · rintro ⟨⟨k', j'⟩, hp, he⟩
    simp only [l9F_sh, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [l9F_memLV_top (by norm_num)] at hp
    rcases hp with ⟨hk, hj⟩ | ⟨hk, hj⟩
    · left; exact ⟨hk, by omega⟩
    · right; exact ⟨hk, by omega⟩

/-! ### Transport of the local checks -/

theorem l9F_path_map (f : Pt → Pt) (hf : Function.Injective f) (x : Pt) (t : List Pt)
    (h : (x :: t).Nodup) :
    IsPathOn ((x :: t).map f).toFinset (pathEdges ((x :: t).map f)).toFinset (f x)
      (f (l9F_last x t)) := by
  have hP := l9F_isPathOn (f x) (t.map f) (by rw [← List.map_cons]; exact h.map hf)
  rw [l9F_last_map] at hP
  simpa only [List.map_cons] using hP

theorem l9F_tr_mid {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) (s : Var → ℕ) (L' : List (Sym2 Pt))
    (hL : L'.map (Sym2.map (l9F_sh (i - 1))) = l9F_Lmid s i) (x0 y0 : Pt) (t1 t2 : List Pt)
    (hok : l9F_okMid L' x0 y0 t1 t2) :
    ∃ (W₁ W₂ : Finset Pt) (P₁ P₂ : Finset (Sym2 Pt)) (x y u v : Pt),
      Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = layerVerts n i ∧ P₁ ∪ P₂ = (l9F_Lmid s i).toFinset ∧
      x ∈ ifaceX i ∧ y ∈ ifaceY i ∧
      ((u ∈ ifaceA i ∧ v ∈ ifaceB i) ∨ (u ∈ ifaceB i ∧ v ∈ ifaceA i)) ∧
      IsPathOn W₁ P₁ x u ∧ IsPathOn W₂ P₂ y v := by
  obtain ⟨hn1, hn2, hdj, hV1, hV2, hE1, hE2, hx, hy, hend⟩ := hok
  have hf := l9F_sh_inj (i - 1)
  refine ⟨((x0 :: t1).map (l9F_sh (i - 1))).toFinset, ((y0 :: t2).map (l9F_sh (i - 1))).toFinset,
    (pathEdges ((x0 :: t1).map (l9F_sh (i - 1)))).toFinset,
    (pathEdges ((y0 :: t2).map (l9F_sh (i - 1)))).toFinset,
    l9F_sh (i - 1) x0, l9F_sh (i - 1) y0, l9F_sh (i - 1) (l9F_last x0 t1),
    l9F_sh (i - 1) (l9F_last y0 t2), ?_, ?_, ?_, l9F_sh_ifX x0 hx, l9F_sh_ifY y0 hy, ?_,
    l9F_path_map _ hf x0 t1 hn1, l9F_path_map _ hf y0 t2 hn2⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [List.mem_toFinset, List.mem_map] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, hpq⟩ := hb
    have := hf hpq
    subst this
    exact hdj q hp hq
  · ext a
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
    rw [l9F_LV_mid_sh h1 h2]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, hV1 p (List.mem_append_left _ hp), rfl⟩
      · exact ⟨p, hV1 p (List.mem_append_right _ hp), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_append.1 (hV2 p hp) with h | h
      · exact Or.inl ⟨p, h, rfl⟩
      · exact Or.inr ⟨p, h, rfl⟩
  · rw [← hL]
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, l9F_pe_map, List.mem_map]
    constructor
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact ⟨g, hE1 g (List.mem_append_left _ hg), rfl⟩
      · exact ⟨g, hE1 g (List.mem_append_right _ hg), rfl⟩
    · rintro ⟨g, hg, rfl⟩
      rcases List.mem_append.1 (hE2 g hg) with h | h
      · exact Or.inl ⟨g, h, rfl⟩
      · exact Or.inr ⟨g, h, rfl⟩
  · rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨l9F_sh_ifA h1 _ ha, l9F_sh_ifB h1 _ hb⟩
    · exact Or.inr ⟨l9F_sh_ifB h1 _ ha, l9F_sh_ifA h1 _ hb⟩

theorem l9F_tr_top {n : ℕ} (hn : 1 ≤ n) (s : Var → ℕ) (L' : List (Sym2 Pt))
    (hL : L'.map (Sym2.map (l9F_sh (n - 1))) = l9F_Ltop s n) (x0 : Pt) (t : List Pt)
    (hok : l9F_okOne (layerVerts 1 1) (ifaceX 1) (ifaceY 1) L' x0 t) :
    ∃ u ∈ ifaceX n, ∃ v ∈ ifaceY n, IsPathOn (layerVerts n n) (l9F_Ltop s n).toFinset u v := by
  obtain ⟨hnd, hV1, hV2, hE1, hE2, hx, hy⟩ := hok
  have hf := l9F_sh_inj (n - 1)
  refine ⟨_, l9F_sh_ifX x0 hx, _, l9F_sh_ifY _ hy, ?_⟩
  have hP := l9F_path_map _ hf x0 t hnd
  have hW : ((x0 :: t).map (l9F_sh (n - 1))).toFinset = layerVerts n n := by
    ext a
    simp only [List.mem_toFinset, List.mem_map]
    rw [l9F_LV_top_sh hn]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hV1 p hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hV2 p hp, rfl⟩
  have hE : (pathEdges ((x0 :: t).map (l9F_sh (n - 1)))).toFinset = (l9F_Ltop s n).toFinset := by
    rw [← hL]
    ext e
    simp only [List.mem_toFinset, l9F_pe_map, List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hE1 g hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hE2 g hg, rfl⟩
  rw [hW, hE] at hP
  exact hP

theorem l9F_tr_0 (n : ℕ) (L : List (Sym2 Pt)) (x0 : Pt) (t : List Pt)
    (hok : l9F_okOne (layerVerts 1 0) (ifaceA 0) (ifaceB 0) L x0 t) :
    ∃ u ∈ ifaceA 0, ∃ v ∈ ifaceB 0, IsPathOn (layerVerts n 0) L.toFinset u v := by
  obtain ⟨hnd, hV1, hV2, hE1, hE2, hx, hy⟩ := hok
  refine ⟨_, hx, _, hy, ?_⟩
  have hP := l9F_isPathOn x0 t hnd
  have hW : (x0 :: t).toFinset = layerVerts n 0 := by
    have : layerVerts n 0 = layerVerts 1 0 := by simp [layerVerts]
    rw [this]
    ext a
    simp only [List.mem_toFinset]
    exact ⟨hV1 a, hV2 a⟩
  have hE : (pathEdges (x0 :: t)).toFinset = L.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    exact ⟨hE1 e, hE2 e⟩
  rw [hW, hE] at hP
  exact hP


/-! ### (⇒) -/

theorem l9F_vl_of {n : ℕ} {s : Var → ℕ} (hv : ValidStates n s) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    l9F_vl (s (.A i)) (s (.B (i - 1))) (s (.B i)) (s (.D i)) (s (.E i)) := by
  obtain ⟨v1, v2, v3, v4⟩ := hv i h1 h2
  refine ⟨v1, ?_, ?_, ?_⟩
  · by_cases h : s (.D i) = 2
    · exact Or.inr (v2 h)
    · exact Or.inl h
  · by_cases h : s (.E i) = 2
    · right
      by_cases hb : s (.B (i - 1)) = 1
      · right; intro hb'; exact v3 h (by rw [hb, hb'])
      · left; exact hb
    · exact Or.inl h
  · by_cases h : s (.E i) = 3 ∨ s (.E i) = 4
    · exact Or.inr (v4 h)
    · left; omega

theorem l9F_fwd {n : ℕ} (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) (hT : IsTourOf (G n) H) :
    LayerPathInvariant H := by
  obtain ⟨hs, hv, heq⟩ := tour_structure n hn H hT
  have hraw : raw H = stateEdges n (statesOf n H) := by
    have := raw_tourOf n hn (statesOf n H)
    rwa [heq] at this
  generalize statesOf n H = s at hs hv hraw
  have hLR : ∀ i, layerRestrict H i = stateEdges n s ∩ (layerVerts n i).sym2 := fun i => by
    rw [layerRestrict, hraw]
  refine ⟨?_, ?_, ?_⟩
  · have hc : s .C0 < 2 := (hs .C0).1 trivial
    have ha : s (.A 0) < 2 := (hs (.A 0)).1 hn
    have hb : s (.B 0) < 2 := (hs (.B 0)).1 hn
    have hloc := l9F_local_0 _ hc _ ha _ hb
    rw [hLR, l9F_LR_0 hn, l9F_L0_eq s]
    exact l9F_tr_0 n _ _ _ hloc
  · have ha : s (.A (n - 1)) < 2 := (hs (.A (n - 1))).1 (show n - 1 < n by omega)
    have hb : s (.B (n - 1)) < 2 := (hs (.B (n - 1))).1 (show n - 1 < n by omega)
    have hloc := l9F_local_top _ ha _ hb
    have hL := l9F_top_map hn s 0 (s (.A (n - 1))) (s (.B (n - 1))) 0 0 0 0 rfl rfl
    rw [hLR, l9F_LR_top hn]
    exact l9F_tr_top hn s _ hL _ _ hloc
  · intro i h1 h2
    have ha0 : s (.A (i - 1)) < 2 := (hs (.A (i - 1))).1 (show i - 1 < n by omega)
    have hb0 : s (.B (i - 1)) < 2 := (hs (.B (i - 1))).1 (show i - 1 < n by omega)
    have ha1 : s (.A i) < 2 := (hs (.A i)).1 h2
    have hb1 : s (.B i) < 2 := (hs (.B i)).1 h2
    have hd : s (.D i) < 3 := (hs (.D i)).1 ⟨h1, h2⟩
    have he : s (.E i) < 5 := (hs (.E i)).1 ⟨h1, h2⟩
    have hloc := l9F_local_mid _ ha0 _ hb0 _ ha1 _ hb1 _ hd _ he (l9F_vl_of hv h1 h2)
    have hL := l9F_mid_map h1 s 0 _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hd he
    rw [hLR, l9F_LR_mid h1 h2]
    exact l9F_tr_mid h1 h2 s _ hL _ _ _ _ hloc

/-! ### (⇐) -/

/-- Reachability of a named point from `r` in the graph of `H`. -/
def l9F_R {n : ℕ} (H : Finset (Sym2 (Vtx n))) (r : Vtx n) (p : Pt) : Prop :=
  ∃ hp : p ∈ vertices n, (SimpleGraph.fromEdgeSet (H : Set (Sym2 (Vtx n)))).Reachable r ⟨p, hp⟩

theorem l9F_R_edge {n : ℕ} {H : Finset (Sym2 (Vtx n))} {r : Vtx n} {a b : Pt}
    (h : s(a, b) ∈ raw H) (hab : a ≠ b) (ha : l9F_R H r a) : l9F_R H r b := by
  obtain ⟨x, y, rfl, rfl, hxy⟩ := l9F_mem_raw h
  obtain ⟨hp, hr⟩ := ha
  refine ⟨y.2, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨hxy, ?_⟩
  intro e
  exact hab (congrArg Subtype.val e)

theorem l9F_R_walk {n : ℕ} {H : Finset (Sym2 (Vtx n))} {r : Vtx n} {P : Finset (Sym2 Pt)}
    (hP : P ⊆ raw H) {a b : Pt} (w : (SimpleGraph.fromEdgeSet (P : Set (Sym2 Pt))).Walk a b)
    (ha : l9F_R H r a) : ∀ c ∈ w.support, l9F_R H r c := by
  induction w with
  | nil => intro c hc; simp at hc; subst hc; exact ha
  | cons h p ih =>
    intro c hc
    rw [SimpleGraph.fromEdgeSet_adj] at h
    have hb := l9F_R_edge (hP h.1) h.2 ha
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ha
    · exact ih hb c hc

theorem l9F_R_path {n : ℕ} {H : Finset (Sym2 (Vtx n))} {r : Vtx n} {W : Finset Pt}
    {P : Finset (Sym2 Pt)} {u v : Pt} (hP : P ⊆ raw H) (hp : IsPathOn W P u v)
    (hu : l9F_R H r u) : ∀ c ∈ W, l9F_R H r c := by
  obtain ⟨w, -, hW, -⟩ := hp
  intro c hc
  rw [← hW, List.mem_toFinset] at hc
  exact l9F_R_walk hP w hu c hc

theorem l9F_ifX_sub {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ∀ p ∈ ifaceX i, p ∈ layerVerts n (i - 1) := by
  intro p hp
  simp only [ifaceX, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
  · rw [h0]
    rcases hp with rfl | rfl | rfl <;> simp [l9F_memLV_0, h0]
  · rcases hp with rfl | rfl | rfl <;> simp [l9F_memLV_mid h0 (show i - 1 < n by omega)]

theorem l9F_ifY_sub {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ∀ p ∈ ifaceY i, p ∈ layerVerts n (i - 1) := by
  intro p hp
  simp only [ifaceY, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
  · rw [h0]
    rcases hp with rfl | rfl | rfl <;> simp [l9F_memLV_0, h0]
  · rcases hp with rfl | rfl | rfl <;> simp [l9F_memLV_mid h0 (show i - 1 < n by omega)]

theorem l9F_vert_layer {n : ℕ} (hn : 1 ≤ n) (p : Pt) (hp : p ∈ vertices n) :
    ∃ i ≤ n, p ∈ layerVerts n i := by
  obtain ⟨k, j⟩ := p
  rw [mem_vertices_iff] at hp
  have hj : j ≤ n := by cases k <;> simp [IsVertex] at hp <;> omega
  refine ⟨j, hj, ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [l9F_memLV_0]
    cases k <;> simp [IsVertex] at hp ⊢
  · rcases Nat.lt_or_ge j n with h3 | h3
    · rw [l9F_memLV_mid h0 h3]
      cases k <;> simp
    · obtain rfl : j = n := by omega
      rw [l9F_memLV_top hn]
      cases k <;> simp [IsVertex] at hp ⊢

theorem l9F_bwd {n : ℕ} (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) (h2 : IsTwoRegularSubgraph H)
    (hL : LayerPathInvariant H) : IsTourOf (G n) H := by
  obtain ⟨⟨u0, hu0, v0, hv0, hp0⟩, ⟨ut, hut, vt, hvt, hpt⟩, hmid⟩ := hL
  have hu0v : u0 ∈ vertices n := by
    simp only [ifaceA, Finset.mem_insert, Finset.mem_singleton] at hu0
    rcases hu0 with rfl | rfl | rfl <;> simp [mem_vertices_iff, IsVertex] <;> omega
  let r : Vtx n := ⟨u0, hu0v⟩
  have hsub : ∀ i, layerRestrict H i ⊆ raw H := fun i => Finset.inter_subset_left
  have hall : ∀ i, i ≤ n → ∀ p ∈ layerVerts n i, l9F_R H r p := by
    intro i
    induction i with
    | zero =>
      intro _
      exact l9F_R_path (hsub 0) hp0 ⟨hu0v, SimpleGraph.Reachable.refl _⟩
    | succ k ih =>
      intro hk
      rcases Nat.lt_or_ge (k + 1) n with hk' | hk'
      · obtain ⟨W₁, W₂, P₁, P₂, x, y, u, v, -, hW, hP, hx, hy, -, hp1, hp2⟩ :=
          hmid (k + 1) (by omega) hk'
        have hx' := ih (by omega) x (l9F_ifX_sub (by omega) hk x hx)
        have hy' := ih (by omega) y (l9F_ifY_sub (by omega) hk y hy)
        have hs1 : P₁ ⊆ raw H := fun e he => hsub _ (hP ▸ Finset.mem_union_left _ he)
        have hs2 : P₂ ⊆ raw H := fun e he => hsub _ (hP ▸ Finset.mem_union_right _ he)
        intro p hp
        rw [← hW, Finset.mem_union] at hp
        rcases hp with hp | hp
        · exact l9F_R_path hs1 hp1 hx' p hp
        · exact l9F_R_path hs2 hp2 hy' p hp
      · obtain rfl : k + 1 = n := by omega
        have hx' := ih (by omega) ut (l9F_ifX_sub (by omega) le_rfl ut hut)
        exact l9F_R_path (hsub _) hpt hx'
  have : Nonempty (Vtx n) := ⟨r⟩
  refine isTourOf_of (fun e he => h2.1 he) h2.2 ?_
  have hreach : ∀ v : Vtx n, (SimpleGraph.fromEdgeSet (H : Set (Sym2 (Vtx n)))).Reachable r v := by
    intro v
    obtain ⟨i, hi, hv⟩ := l9F_vert_layer hn v.1 v.2
    obtain ⟨_, h⟩ := hall i hi v.1 hv
    exact h
  intro v w
  exact (hreach v).symm.trans (hreach w)

/-- **Lemma 9**. -/
theorem lemma_9_proof (n : ℕ) (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) :
    IsTourOf (G n) H ↔ IsTwoRegularSubgraph H ∧ LayerPathInvariant H := by
  constructor
  · intro hT
    exact ⟨⟨fun e he => hT.subset e he, hT.deg⟩, l9F_fwd hn H hT⟩
  · rintro ⟨h2, hL⟩
    exact l9F_bwd hn H h2 hL

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) :
    IsTourOf (G n) H ↔ IsTwoRegularSubgraph H ∧ LayerPathInvariant H := by
  apply TwoOptAllExp.TSP.lemma_9_proof <;> assumption
