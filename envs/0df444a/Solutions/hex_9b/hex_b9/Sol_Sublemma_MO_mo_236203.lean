-- Prove2me | solution 1 for Sublemma.MO.mo_236203
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:50.704217+00:00
-- url     : https://prove2.me/submissions/ccccaf10-2ff0-4735-a911-ff4c5ce0b0a6

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Sublemma_Rem_mo_236203

set_option autoImplicit false

open Problem

theorem solution : ∀ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → Pos (Pos (Pos f)) n = Pos f n := by
  classical
  intro f n hn
  have mono : ∀ (u : ℕ → ℕ) (z w : ℕ), 1 ≤ z → z < w → u z = u w →
      Problem.Pos u z < Problem.Pos u w := by
    intro u z w hz hzw huz
    unfold Problem.Pos
    have hsub : (Finset.Icc 1 z).filter (fun x => u x = u z) ⊆
        (Finset.Icc 1 w).filter (fun x => u x = u w) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      exact ⟨⟨hy.1.1, by omega⟩, hy.2.trans huz⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, rfl⟩, ?_⟩
    intro h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    omega
  have mg := mono (Problem.Pos f)
  generalize hgdef : Problem.Pos f = g at *
  have mf : ∀ z w, 1 ≤ z → z < w → f z = f w → g z < g w := by
    intro z w a b c
    have := mono f z w a b c
    rw [hgdef] at this
    exact this
  have gx : ∀ x, g x = ((Finset.Icc 1 x).filter (fun y => f y = f x)).card := by
    intro x; rw [← hgdef]; rfl
  have hg1 : ∀ x, 1 ≤ x → 1 ≤ g x := by
    intro x hx
    rw [gx]
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx, le_rfl⟩, rfl⟩⟩
  have prev : ∀ x, 1 ≤ x → 2 ≤ g x →
      ∃ y, 1 ≤ y ∧ y < x ∧ f y = f x ∧ g y + 1 = g x := by
    intro x hx h2
    have hsplit : (Finset.Icc 1 x).filter (fun y => f y = f x) =
        insert x ((Finset.Ico 1 x).filter (fun y => f y = f x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hy : y = x
        · exact Or.inl hy
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · rintro (hy | ⟨⟨h1, h2⟩, h3⟩)
        · subst hy; exact ⟨⟨hx, le_rfl⟩, rfl⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩
    have hcard : g x = ((Finset.Ico 1 x).filter (fun y => f y = f x)).card + 1 := by
      rw [gx, hsplit, Finset.card_insert_of_notMem]
      simp [Finset.mem_filter]
    have hne : ((Finset.Ico 1 x).filter (fun y => f y = f x)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨y, hyE, hyle⟩ : ∃ y ∈ (Finset.Ico 1 x).filter (fun y => f y = f x),
        ∀ z ∈ (Finset.Ico 1 x).filter (fun y => f y = f x), z ≤ y :=
      ⟨_, Finset.max'_mem _ hne, fun z hz => Finset.le_max' _ z hz⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hyE
    obtain ⟨hy3, hy4⟩ := Finset.mem_Ico.1 hy1
    have heq : (Finset.Icc 1 y).filter (fun z => f z = f y) =
        (Finset.Ico 1 x).filter (fun y => f y = f x) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      rw [hy2]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨⟨a, by omega⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩
        have := hyle z (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨a, b⟩, c⟩)
        exact ⟨⟨a, this⟩, c⟩
    refine ⟨y, hy3, hy4, hy2, ?_⟩
    rw [gx y, heq]
    omega
  choose! P hP using prev
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Finset ℕ, ∀ j n x, x ∈ S j n ↔ 1 ≤ x ∧ x ≤ n ∧ g x = j :=
    ⟨fun j n => (Finset.Icc 1 n).filter (fun x => g x = j), by
      intro j n x
      simp [Finset.mem_filter, Finset.mem_Icc, and_assoc]⟩
  have hh : ∀ x, Problem.Pos g x = (S (g x) x).card := by
    intro x
    unfold Problem.Pos
    congr 1
    ext y
    simp [hS, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have D : ∀ j, 1 ≤ j → ∀ n, (S (j + 1) n).card ≤ (S j (n - 1)).card := by
    intro j hj n
    apply Finset.card_le_card_of_injOn P
    · intro x hx
      obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hx
      obtain ⟨p1, p2, p3, p4⟩ := hP x a1 (by omega)
      exact (hS _ _ _).2 ⟨p1, by omega, by omega⟩
    · intro x hx y hy hxy
      obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hx
      obtain ⟨b1, b2, b3⟩ := (hS _ _ _).1 hy
      obtain ⟨p1, p2, p3, p4⟩ := hP x a1 (by omega)
      obtain ⟨q1, q2, q3, q4⟩ := hP y b1 (by omega)
      have hxy' : P x = P y := hxy
      have hf : f x = f y := by rw [← p3, ← q3, hxy']
      rcases lt_trichotomy x y with h | h | h
      · have := mf x y a1 h hf; omega
      · exact h
      · have := mf y x b1 h hf.symm; omega
  have mon : ∀ n, ∀ j, S j (n - 1) ⊆ S j n := by
    intro n j y hy
    obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hy
    exact (hS _ _ _).2 ⟨a1, by omega, a3⟩
  have C : ∀ k j, 1 ≤ j → ∀ n, (S (j + k) n).card ≤ (S j n).card := by
    intro k
    induction k with
    | zero => intro j hj n; simp
    | succ k ih =>
      intro j hj n
      have h1 := D (j + k) (by omega) n
      have h2 := Finset.card_le_card (mon n (j + k))
      have h3 := ih j hj n
      rw [← add_assoc]
      omega
  have ha1 := hg1 n hn
  have hnS : n ∈ S (g n) n := (hS _ _ _).2 ⟨hn, le_rfl, rfl⟩
  have hstrict : (S (g n) (n - 1)).card < (S (g n) n).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (mon n (g n))]
    refine ⟨n, hnS, ?_⟩
    intro h
    have := ((hS _ _ _).1 h).2.1
    omega
  -- upper bound on g x
  have upper : ∀ x, 1 ≤ x → x ≤ n → (S (g x) x).card = (S (g n) n).card → g x ≤ g n := by
    intro x hx hxn heq
    by_contra hlt
    have hlt := Nat.lt_of_not_le hlt
    have h1 : (S (g x) x).card ≤ (S (g x) n).card :=
      Finset.card_le_card (fun y hy => by
        obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hy
        exact (hS _ _ _).2 ⟨a1, by omega, a3⟩)
    have h2 := D (g x - 1) (by omega) n
    rw [Nat.sub_add_cancel (by omega)] at h2
    have h3 := C (g x - 1 - g n) (g n) ha1 (n - 1)
    rw [show g n + (g x - 1 - g n) = g x - 1 by omega] at h3
    omega
  -- surjectivity
  have surj : ∀ j, 1 ≤ j → j ≤ g n →
      ∃ x, 1 ≤ x ∧ x ≤ n ∧ g x = j ∧ (S (g x) x).card = (S (g n) n).card := by
    intro j hj1 hj2
    have hex : ∃ x, (S (g n) n).card ≤ (S j x).card :=
      ⟨n, by
        have := C (g n - j) j hj1 n
        rw [show j + (g n - j) = g n by omega] at this
        exact this⟩
    have hn0 : (S (g n) n).card ≤ (S j n).card := by
      have := C (g n - j) j hj1 n
      rw [show j + (g n - j) = g n by omega] at this
      exact this
    obtain ⟨x0, hx0, hmin'⟩ : ∃ x0, (S (g n) n).card ≤ (S j x0).card ∧
        ∀ y, y < x0 → ¬ ((S (g n) n).card ≤ (S j y).card) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun y hy => Nat.find_min hex hy⟩
    have hx0n : x0 ≤ n := by
      by_contra hc
      exact hmin' n (by omega) hn0
    have hm : 1 ≤ (S (g n) n).card := Finset.card_pos.2 ⟨n, hnS⟩
    have hx0pos : 1 ≤ x0 := by
      by_contra h0
      have h00 : x0 = 0 := by omega
      have e : S j x0 = ∅ := by
        ext y
        simp only [Finset.notMem_empty, iff_false]
        intro hy
        have := ((hS _ _ _).1 hy)
        omega
      rw [e, Finset.card_empty] at hx0
      omega
    have hmin : ¬ ((S (g n) n).card ≤ (S j (x0 - 1)).card) :=
      hmin' (x0 - 1) (by omega)
    have hgj : g x0 = j := by
      by_contra hne
      apply hmin
      refine hx0.trans (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hy
      refine (hS _ _ _).2 ⟨a1, ?_, a3⟩
      rcases Nat.lt_or_ge y x0 with h | h
      · omega
      · exfalso; apply hne; have : y = x0 := by omega
        rw [← this]; exact a3
    have hle : (S j x0).card ≤ (S j (x0 - 1)).card + 1 := by
      calc (S j x0).card ≤ (insert x0 (S j (x0 - 1))).card := by
            apply Finset.card_le_card
            intro y hy
            obtain ⟨a1, a2, a3⟩ := (hS _ _ _).1 hy
            rw [Finset.mem_insert]
            by_cases h : y = x0
            · exact Or.inl h
            · exact Or.inr ((hS _ _ _).2 ⟨a1, by omega, a3⟩)
        _ ≤ _ := Finset.card_insert_le _ _
    refine ⟨x0, hx0pos, hx0n, hgj, ?_⟩
    rw [hgj]
    omega
  -- assemble
  have key : (Finset.filter (fun x => Problem.Pos g x = Problem.Pos g n)
      (Finset.Icc 1 n)).card = (Finset.Icc 1 (g n)).card := by
    apply Finset.card_bij (fun x _ => g x)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx3, hx4⟩ := Finset.mem_Icc.1 hx1
      rw [hh, hh] at hx2
      exact Finset.mem_Icc.2 ⟨hg1 x hx3, upper x hx3 hx4 hx2⟩
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      obtain ⟨hx3, hx4⟩ := Finset.mem_Icc.1 hx1
      obtain ⟨hy3, hy4⟩ := Finset.mem_Icc.1 hy1
      rcases lt_trichotomy x y with h | h | h
      · have := mg x y hx3 h hxy; omega
      · exact h
      · have := mg y x hy3 h hxy.symm; omega
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨x, x1, x2, x3, x4⟩ := surj j hj1 hj2
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨x1, x2⟩, ?_⟩, x3⟩
      rw [hh, hh]; exact x4
  rw [Problem.Pos, key]
  simp
