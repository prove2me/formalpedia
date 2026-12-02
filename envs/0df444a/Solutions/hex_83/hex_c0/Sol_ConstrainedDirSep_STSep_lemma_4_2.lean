-- Prove2me | solution 1 for ConstrainedDirSep.STSep.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:04.27714+00:00
-- url     : https://prove2.me/submissions/ab3b9610-c0bd-4a29-8c1f-9305616a02ab

import Definitions.hex_75.hex_7b.Def_ConstrainedDirSep_STSep_Quadrant
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic
set_option autoImplicit false
open ConstrainedDirSep.STSep

private theorem mem_se_thresholds (Q : Finset Quadrant) (p b : ℕ) :
    b ∈ seThresholds Q p ↔ ∃ a, Quadrant.se a b ∈ Q ∧ a ≤ p := by
  constructor
  · intro hb
    obtain ⟨c, hc, hb⟩ := Finset.mem_biUnion.mp hb
    cases c with
    | se a c =>
      by_cases ha : a ≤ p
      · simp only [ha, ↓reduceIte, Finset.mem_singleton] at hb
        subst c
        exact ⟨a, hc, ha⟩
      · simp [ha] at hb
    | nw a c => simp at hb
  · rintro ⟨a, hc, ha⟩
    exact Finset.mem_biUnion.mpr ⟨Quadrant.se a b, hc, by simp [ha]⟩

private theorem mem_nw_thresholds (Q : Finset Quadrant) (p b : ℕ) :
    b ∈ nwThresholds Q p ↔ ∃ a, Quadrant.nw a b ∈ Q ∧ p ≤ a := by
  constructor
  · intro hb
    obtain ⟨c, hc, hb⟩ := Finset.mem_biUnion.mp hb
    cases c with
    | nw a c =>
      by_cases ha : p ≤ a
      · simp only [ha, ↓reduceIte, Finset.mem_singleton] at hb
        subst c
        exact ⟨a, hc, ha⟩
      · simp [ha] at hb
    | se a c => simp at hb
  · rintro ⟨a, hc, ha⟩
    exact Finset.mem_biUnion.mpr ⟨Quadrant.nw a b, hc, by simp [ha]⟩

theorem solution (Q : Finset Quadrant) (di dj : ℕ)
    (hQ : ∀ c ∈ Q, c.WellRanged di dj) :
    MonotoneOn (lowerL Q) (Set.Icc 1 di) ∧
    MonotoneOn (upperU Q dj) (Set.Icc 1 di) ∧
    (∀ p : ℕ, 1 ≤ p → p ≤ di →
      1 ≤ lowerL Q p ∧ lowerL Q p ≤ (dj : ℤ) + 1 ∧
        0 ≤ upperU Q dj p ∧ upperU Q dj p ≤ (dj : ℤ)) ∧
    ∀ p q : ℕ, 1 ≤ p → p ≤ di → 1 ≤ q → q ≤ dj →
      ((p, q) ∈ window Q di dj ↔
        lowerL Q p ≤ (q : ℤ) ∧ (q : ℤ) ≤ upperU Q dj p) := by
  classical
  have hse : ∀ p b, b ∈ seThresholds Q p → b ≤ dj := by
    intro p b hb
    obtain ⟨a, hc, _⟩ := (mem_se_thresholds Q p b).mp hb
    exact (hQ _ hc).2.2
  have hnw : ∀ p b, b ∈ nwThresholds Q p → 1 ≤ b := by
    intro p b hb
    obtain ⟨a, hc, _⟩ := (mem_nw_thresholds Q p b).mp hb
    exact (hQ _ hc).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have hs : seThresholds Q p ⊆ seThresholds Q q := by
      intro b hb
      obtain ⟨a, hc, ha⟩ := (mem_se_thresholds Q p b).mp hb
      exact (mem_se_thresholds Q q b).mpr ⟨a, hc, ha.trans hpq⟩
    have hh := Finset.sup_mono (f := id) hs
    dsimp [lowerL]
    omega
  · intro p hp q hq hpq
    have hs : insert (dj + 1) (nwThresholds Q q) ⊆ insert (dj + 1) (nwThresholds Q p) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_insert_self _ _
      · obtain ⟨a, hc, ha⟩ := (mem_nw_thresholds Q q b).mp hb
        exact Finset.mem_insert_of_mem ((mem_nw_thresholds Q p b).mpr ⟨a, hc, hpq.trans ha⟩)
    have hh := Finset.min'_subset (Finset.insert_nonempty (dj + 1) (nwThresholds Q q)) hs
    dsimp [upperU]
    omega
  · intro p hp hpi
    have hl : (seThresholds Q p).sup id ≤ dj := Finset.sup_le (hse p)
    have hu : (insert (dj + 1) (nwThresholds Q p)).min' (Finset.insert_nonempty _ _) ≤ dj + 1 :=
      Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hlow : 1 ≤ (insert (dj + 1) (nwThresholds Q p)).min' (Finset.insert_nonempty _ _) := by
      apply Finset.le_min'
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · omega
      · exact hnw p b hb
    dsimp [lowerL, upperU]
    omega
  · intro p q hp hpi hq hqj
    constructor
    · intro hw
      have hl : (seThresholds Q p).sup id ≤ q - 1 := by
        apply Finset.sup_le
        intro b hb
        change b ≤ q - 1
        obtain ⟨a, hc, ha⟩ := (mem_se_thresholds Q p b).mp hb
        have hh := hw.2.2.2.2 (Quadrant.se a b) hc
        dsimp [Quadrant.Holds] at hh
        omega
      have hu : q + 1 ≤ (insert (dj + 1) (nwThresholds Q p)).min' (Finset.insert_nonempty _ _) := by
        apply Finset.le_min'
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · omega
        · obtain ⟨a, hc, ha⟩ := (mem_nw_thresholds Q p b).mp hb
          have hh := hw.2.2.2.2 (Quadrant.nw a b) hc
          dsimp [Quadrant.Holds] at hh
          omega
      dsimp [lowerL, upperU]
      omega
    · rintro ⟨hl, hu⟩
      refine ⟨hp, hpi, hq, hqj, ?_⟩
      intro c hc
      cases c with
      | se a b =>
        change ¬ (a ≤ p ∧ q ≤ b)
        rintro ⟨ha, hb⟩
        have hmem := (mem_se_thresholds Q p b).mpr ⟨a, hc, ha⟩
        have hsup : b ≤ (seThresholds Q p).sup id := Finset.le_sup (f := id) hmem
        dsimp [lowerL] at hl
        omega
      | nw a b =>
        change ¬ (p ≤ a ∧ b ≤ q)
        rintro ⟨ha, hb⟩
        have hmem := (mem_nw_thresholds Q p b).mpr ⟨a, hc, ha⟩
        have hmin : (insert (dj + 1) (nwThresholds Q p)).min' (Finset.insert_nonempty _ _) ≤ b :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem hmem)
        dsimp [upperU] at hu
        omega
