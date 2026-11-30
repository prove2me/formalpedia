-- Prove2me | solution 1 for Kyprianou.Ch06.firstStrictLadderEpochCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:21:33.750128+00:00
-- url     : https://prove2.me/submissions/e6dd2d69-362a-4e83-a519-808aeba47ab4

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open Set
set_option autoImplicit false

/-- Deterministic first strict ascending ladder epoch, with infinity for no hit. -/
theorem solution (S : Nat → Real) :
    let N : WithTop Nat := sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n})
    (∀ k : Nat, N = (k : WithTop Nat) ↔
      0 < k ∧ 0 < S k ∧ ∀ j : Nat, 0 < j → j < k → S j ≤ 0) ∧
    (∀ k : Nat, (k : WithTop Nat) < N ↔
      ∀ j : Nat, 0 < j → j ≤ k → S j ≤ 0) := by
  dsimp only
  let A : Set Nat := {n | 0 < n ∧ 0 < S n}
  let N : WithTop Nat := sInf ((fun n : Nat => (n : WithTop Nat)) '' A)
  change (∀ k : Nat, N = (k : WithTop Nat) ↔ _) ∧
    (∀ k : Nat, (k : WithTop Nat) < N ↔ _)
  by_cases h : A.Nonempty
  · have hmin : sInf A ∈ A := Nat.sInf_mem h
    have hN : N = ((sInf A : Nat) : WithTop Nat) := (WithTop.coe_sInf' h ⟨0,fun _ _ => Nat.zero_le _⟩).symm
    constructor
    · intro k
      rw [hN]
      rw [show ((sInf A : Nat) : WithTop Nat) = (k : WithTop Nat) ↔ sInf A = k from WithTop.coe_inj]
      constructor
      · intro hk
        have hkA : k ∈ A := hk ▸ hmin
        refine ⟨hkA.1,hkA.2,?_⟩
        intro j hj hjk
        by_contra! hp
        have hjA : j ∈ A := ⟨hj,hp⟩
        have hle := Nat.sInf_le hjA
        omega
      · rintro ⟨hk,hsk,hprev⟩
        have hkA : k ∈ A := ⟨hk,hsk⟩
        have hle := Nat.sInf_le hkA
        by_contra! hn
        have hlt : sInf A < k := by omega
        exact (not_lt_of_ge (hprev _ hmin.1 hlt)) hmin.2
    · intro k
      rw [hN]
      rw [show (k : WithTop Nat) < ((sInf A : Nat) : WithTop Nat) ↔ k < sInf A from WithTop.coe_lt_coe]
      constructor
      · intro hk j hj hjk
        by_contra! hp
        have hh := Nat.sInf_le (show j ∈ A from ⟨hj,hp⟩)
        omega
      · intro hk
        by_contra! hn
        exact (not_lt_of_ge (hk _ hmin.1 hn)) hmin.2
  · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hN : N = ⊤ := by simp [N,he]
    have hp (j : Nat) (hj : 0<j) : S j ≤ 0 := by
      by_contra! hs
      exact h ⟨j,hj,hs⟩
    constructor
    · intro k
      rw [hN]
      constructor
      · simp
      · rintro ⟨hk,hsk,_⟩
        exact False.elim ((not_lt_of_ge (hp k hk)) hsk)
    · intro k
      rw [hN]
      constructor
      · exact fun _ j hj _ => hp j hj
      · exact fun _ => WithTop.coe_lt_top k
