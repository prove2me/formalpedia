-- Prove2me | solution 1 for Kyprianou.Ch06.finiteWalkMaximumSelectorEvents
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:24:48.728969+00:00
-- url     : https://prove2.me/submissions/80f97ddc-9fe6-4131-84df-6ca4f28b61c1

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
open Set
set_option autoImplicit false

/-- Characterise both tie conventions for a finite maximum. -/
theorem solution (S : Nat → Real) (k l : Nat) :
    let high := sSup (S '' {n : Nat | n ≤ k+l})
    let I := {n : Nat | n ≤ k+l ∧ S n = high}
    (sInf I = k ↔
      (∀ j : Nat, j < k → S j < S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k ≤ 0)) ∧
    (sSup I = k ↔
      (∀ j : Nat, j < k → S j ≤ S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k < 0)) := by
  dsimp only
  let R := {n : Nat | n ≤ k+l}
  have hR : R.Finite := Set.finite_le_nat _
  have hRne : R.Nonempty := ⟨0, Nat.zero_le _⟩
  let H := sSup (S '' R)
  let I := {n : Nat | n ≤ k+l ∧ S n = H}
  have him : (S '' R).Finite := hR.image _
  have hmem : H ∈ S '' R := (hRne.image S).csSup_mem him
  have hI : I.Nonempty := by
    obtain ⟨j,hj,he⟩ := hmem
    exact ⟨j,hj,he⟩
  have hf : I.Finite := hR.subset (fun _ h => h.1)
  have hmax (j : Nat) (hj : j ≤ k+l) : S j ≤ H :=
    le_csSup him.bddAbove ⟨j,hj,rfl⟩
  have hfirst : sInf I ∈ I := hI.csInf_mem hf
  have hlast : sSup I ∈ I := hI.csSup_mem hf
  have hidentify (h : ∀ j : Nat, j ≤ k+l → S j ≤ S k) : S k = H := by
    apply le_antisymm (hmax k (Nat.le_add_right _ _))
    apply csSup_le (hRne.image S)
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  change (sInf I = k ↔ _) ∧ (sSup I = k ↔ _)
  constructor
  · constructor
    · intro hk
      have hkI : k ∈ I := hk ▸ hfirst
      constructor
      · intro j hj
        have hjle := hmax j (by omega)
        rw [← hkI.2] at hjle
        apply lt_of_le_of_ne hjle
        intro he
        have hjI : j ∈ I := ⟨by omega,he.trans hkI.2⟩
        have hh := csInf_le hf.bddBelow hjI
        omega
      · intro j hj hjl
        exact sub_nonpos.mpr ((hmax (k+j) (by omega)).trans_eq hkI.2.symm)
    · rintro ⟨hb,ha⟩
      have h : ∀ j : Nat, j ≤ k+l → S j ≤ S k := by
        intro j hj
        rcases lt_trichotomy j k with ht|ht|ht
        · exact (hb j ht).le
        · simp [ht]
        · have hh := ha (j-k) (by omega) (by omega)
          rw [show k+(j-k)=j by omega] at hh
          exact sub_nonpos.mp hh
      have hkI : k ∈ I := ⟨by omega,hidentify h⟩
      apply le_antisymm (csInf_le hf.bddBelow hkI)
      by_contra! hn
      exact (ne_of_lt (hb _ hn)) (hfirst.2.trans hkI.2.symm)
  · constructor
    · intro hk
      have hkI : k ∈ I := hk ▸ hlast
      constructor
      · intro j hj
        exact (hmax j (by omega)).trans_eq hkI.2.symm
      · intro j hj hjl
        apply sub_neg.mpr
        have hle := (hmax (k+j) (by omega)).trans_eq hkI.2.symm
        apply lt_of_le_of_ne hle
        intro he
        have hjI : k+j ∈ I := ⟨by omega,he.trans hkI.2⟩
        have hh := le_csSup hf.bddAbove hjI
        omega
    · rintro ⟨hb,ha⟩
      have h : ∀ j : Nat, j ≤ k+l → S j ≤ S k := by
        intro j hj
        rcases lt_trichotomy j k with ht|ht|ht
        · exact hb j ht
        · simp [ht]
        · have hh := ha (j-k) (by omega) (by omega)
          rw [show k+(j-k)=j by omega] at hh
          exact (sub_neg.mp hh).le
      have hkI : k ∈ I := ⟨by omega,hidentify h⟩
      apply le_antisymm _ (le_csSup hf.bddAbove hkI)
      by_contra! hn
      have hh := ha (sSup I-k) (by omega) (by have := hlast.1; omega)
      rw [show k+(sSup I-k)=sSup I by omega] at hh
      exact (ne_of_lt (sub_neg.mp hh)) (hlast.2.trans hkI.2.symm)
