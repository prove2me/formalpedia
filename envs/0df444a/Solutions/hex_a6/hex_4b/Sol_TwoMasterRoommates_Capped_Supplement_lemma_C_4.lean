-- Prove2me | solution 1 for TwoMasterRoommates.Capped.Supplement.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:52.61657+00:00
-- url     : https://prove2.me/submissions/0142b8b6-07a2-44ef-968f-72f8f01468d5

import Definitions.hex_25.hex_58.Def_TwoMasterRoommates_Capped_Supplement_OneMaster

set_option autoImplicit false

open TwoMasterRoommates.Capped.Supplement

private theorem sorted_last_bound (l : List ℤ) :
    l.Pairwise (· ≤ ·) → ∀ a ∈ l, a ≤ l.getD (l.length - 1) 0 := by
  induction l with
  | nil =>
      intro hl a ha
      cases ha
  | cons b l ih =>
      intro hl a ha
      cases l with
      | nil =>
          have hab : a = b := by simpa only [List.mem_singleton] using ha
          subst a
          simp
      | cons c l =>
          have hs := List.pairwise_cons.mp hl
          rcases List.mem_cons.mp ha with hab | ha
          · subst a
            have hbc : b ≤ c := hs.1 c (by simp)
            have hc := ih hs.2 c (by simp)
            simpa only [List.length_cons, Nat.add_sub_cancel,
              List.getD_cons_succ] using le_trans hbc hc
          · have hlast := ih hs.2 a ha
            simpa only [List.length_cons, Nat.add_sub_cancel,
              List.getD_cons_succ] using hlast

private theorem multiset_last_bound (m : Multiset ℤ) (a : ℤ) (ha : a ∈ m) :
    a ≤ OneMasterInstance.kthSmallest m m.card := by
  have hs : (m.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort m (· ≤ ·)
  have hm : a ∈ m.sort (· ≤ ·) := (Multiset.mem_sort (· ≤ ·)).2 ha
  simpa only [OneMasterInstance.kthSmallest, Multiset.length_sort] using
    sorted_last_bound (m.sort (· ≤ ·)) hs a hm

private theorem comparison_constant_on_cell {C : Finset ℤ} {X : Set ℤ}
    (hX : IsCell C X) {c q q' : ℤ} (hc : c ∈ C)
    (hq : q ∈ X) (hq' : q' ∈ X) :
    c < q ↔ c < q' := by
  rcases hX with ⟨d, hd, rfl⟩ | ⟨lo, hi, hlo, hhi, havoid, rfl⟩
  · have hqd : q = d := Set.mem_singleton_iff.mp hq
    have hq'd : q' = d := Set.mem_singleton_iff.mp hq'
    rw [hqd, hq'd]
  · change InOpen lo hi q at hq
    change InOpen lo hi q' at hq'
    constructor
    · intro h
      by_contra hnot
      have hle : q' ≤ c := le_of_not_gt hnot
      apply havoid c hc
      constructor
      · intro l hl
        exact lt_of_lt_of_le (hq'.1 l hl) hle
      · intro u hu
        exact lt_trans h (hq.2 u hu)
    · intro h
      by_contra hnot
      have hle : q ≤ c := le_of_not_gt hnot
      apply havoid c hc
      constructor
      · intro l hl
        exact lt_of_lt_of_le (hq.1 l hl) hle
      · intro u hu
        exact lt_trans h (hq'.2 u hu)

theorem solution {N : ℕ} (I : OneMasterInstance N) (o : Fin N)
    (ho : I.isOut o = true) (B : Set ℤ) (hB : I.IsLocalBucket o B)
    (a : Fin N)
    (ha : (I.isOut a = true ∧ a ≠ o) ∨
      (I.isOut a = false ∧ I.ρ o < I.ρ a))
    (q q' : ℤ) (hq : q ∈ B) (hq' : q' ∈ B) :
    I.row o a < q ↔ I.row o a < q' := by
  classical
  rcases hB.2 with ⟨X, hcell, hBX⟩
  rw [hBX] at hq hq'
  rcases ha with ha | ha
  · have hcrit : I.row o a ∈ I.critical o := by
      unfold OneMasterInstance.critical
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
    exact comparison_constant_on_cell hcell hcrit hq.1.1 hq'.1.1
  · have haF : a ∈ I.Fplus o :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    have hFne : I.Fplus o ≠ ∅ := by
      intro hzero
      simpa [hzero] using haF
    by_cases hr : I.row o a ≤ I.theta o
    · have hcrit : I.row o a ∈ I.critical o := by
        unfold OneMasterInstance.critical
        apply Finset.mem_union.mpr
        right
        unfold OneMasterInstance.Tset
        rw [if_neg hFne]
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨haF, hr⟩, rfl⟩
      exact comparison_constant_on_cell hcell hcrit hq.1.1 hq'.1.1
    · by_cases hlarge : I.s + 2 ≤ (I.Fplus o).card
      · have hqle : q ≤ I.theta o := by
          simpa only [if_pos hlarge, Set.mem_Iic] using hq.2
        have hq'le : q' ≤ I.theta o := by
          simpa only [if_pos hlarge, Set.mem_Iic] using hq'.2
        have hhigh : I.theta o < I.row o a := lt_of_not_ge hr
        exact iff_of_false
          (not_lt_of_ge (le_trans hqle hhigh.le))
          (not_lt_of_ge (le_trans hq'le hhigh.le))
      · exfalso
        apply hr
        have hmem : I.row o a ∈ I.suffixRanks o := by
          unfold OneMasterInstance.suffixRanks
          exact Multiset.mem_map.mpr ⟨a, haF, rfl⟩
        have hcard : (I.suffixRanks o).card = (I.Fplus o).card := by
          simp only [OneMasterInstance.suffixRanks, Multiset.card_map, Finset.card]
        have hmax := multiset_last_bound (I.suffixRanks o) (I.row o a) hmem
        unfold OneMasterInstance.theta
        rw [min_eq_right (le_of_lt (lt_of_not_ge hlarge))]
        simpa only [hcard] using hmax
