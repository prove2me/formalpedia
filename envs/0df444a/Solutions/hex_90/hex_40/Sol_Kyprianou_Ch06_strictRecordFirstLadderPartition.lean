-- Prove2me | solution 1 for Kyprianou.Ch06.strictRecordFirstLadderPartition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:21:33.985713+00:00
-- url     : https://prove2.me/submissions/56751c09-d365-44f9-8a74-0e159422f486

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice.Nat
open Set
set_option autoImplicit false

/-- A strict positive record has a unique first strict ascending epoch;
the suffix from that epoch ends at another strict record (possibly zero). -/
theorem solution (S : Nat → Real) (hZero : S 0 = 0) (n : Nat) (hn : 0 < n) :
    (∀ i : Nat, i < n → S i < S n) ↔
      ∃! j : Nat, (0 < j ∧ j ≤ n ∧ 0 < S j ∧
        (∀ i : Nat, 0 < i → i < j → S i ≤ 0) ∧
        (∀ i : Nat, i < n-j → S (j+i)-S j < S n-S j)) := by
  constructor
  · intro h
    have hs := h 0 hn
    rw [hZero] at hs
    let A : Set Nat := {j | 0 < j ∧ 0 < S j}
    have hA : A.Nonempty := ⟨n,hn,hs⟩
    let j := sInf A
    have hj : j ∈ A := Nat.sInf_mem hA
    have hjn : j ≤ n := Nat.sInf_le (show n ∈ A from ⟨hn,hs⟩)
    have hp : ∀ i : Nat, 0 < i → i < j → S i ≤ 0 := by
      intro i hi hij
      by_contra! he
      exact (not_le_of_gt hij) (Nat.sInf_le (show i ∈ A from ⟨hi,he⟩))
    refine ⟨j,⟨hj.1,hjn,hj.2,hp,?_⟩,?_⟩
    · intro i hi
      exact sub_lt_sub_right (h _ (by omega)) _
    · intro k hk
      apply le_antisymm
      · by_contra! hlt
        exact (not_lt_of_ge (hk.2.2.2.1 j hj.1 hlt)) hj.2
      · exact Nat.sInf_le (show k ∈ A from ⟨hk.1,hk.2.2.1⟩)
  · rintro ⟨j,hj,_⟩ i hi
    obtain ⟨hjpos,hjn,hSj,hprev,hsuffix⟩ := hj
    have hs : 0 < S n := by
      by_cases h : j=n
      · simpa [← h] using hSj
      · have h0 := hsuffix 0 (by omega)
        simp only [Nat.add_zero,sub_self] at h0
        linarith
    by_cases h : i<j
    · by_cases hi0 : i=0
      · simpa [hi0,hZero] using hs
      · exact lt_of_le_of_lt (hprev _ (Nat.pos_of_ne_zero hi0) h) hs
    · have hlt : i-j < n-j := by omega
      have he := hsuffix (i-j) hlt
      rw [show j+(i-j)=i by omega] at he
      linarith
