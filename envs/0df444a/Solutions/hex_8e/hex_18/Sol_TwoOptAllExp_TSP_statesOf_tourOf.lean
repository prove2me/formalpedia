-- Prove2me | solution 1 for TwoOptAllExp.TSP.statesOf_tourOf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:27:59.990698+00:00
-- url     : https://prove2.me/submissions/fae44397-af55-4d20-9bf3-77865e9d9cd6

import Mathlib
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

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

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s) :
    statesOf n (tourOf n s) = s := by
  apply TwoOptAllExp.TSP.statesOf_tourOf <;> assumption
