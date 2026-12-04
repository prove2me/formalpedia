-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P59.twisting_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:38:40.715179+00:00
-- url     : https://prove2.me/submissions/ae5c7826-ec6d-4441-9272-4c38281e0df1

import Definitions.hex_9c.hex_5b.Def_QAlgorithms_Papers_Independent_Intakenext100_P59

open CategoryTheory
open scoped Simplicial
open QAlgorithms.Papers.Independent.Intakenext100.P59


theorem solution.{u}
    (G : SimplicialObject GrpCat.{u}) (X : SSet.{u}) (tau tauPrime : Twisting G X) :
    (∀ psi : TwistingGauge tau tauPrime,
      ∃ e : TwistedBundleIso tau tauPrime,
        ∀ (n : ℕ) (p : TwistedPoint G X n),
          e.map n p = (p.1 * psi.value n p.2, p.2)) ∧
    (∀ e : TwistedBundleIso tau tauPrime,
      ∃ psi : TwistingGauge tau tauPrime,
        ∀ (n : ℕ) (p : TwistedPoint G X n),
          e.map n p = (p.1 * psi.value n p.2, p.2)) := by
  constructor
  · intro psi
    refine ⟨{
      map := fun n =>
        { toFun := fun p => (p.1 * psi.value n p.2, p.2)
          invFun := fun p => (p.1 * (psi.value n p.2)⁻¹, p.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp }
      overBase := fun _ _ => rfl
      equivariant := fun n g p => by
        simp [twistedLeft, mul_assoc]
      face := fun n i p => by
        by_cases hi : i.val = 0
        · have h0 : i = 0 := Fin.ext hi
          subst h0
          have := psi.faceZero n p.2
          simp only [twistedFace, Fin.val_zero, ↓reduceIte, Equiv.coe_fn_mk, map_mul]
          rw [mul_assoc, ← this, mul_assoc]
        · simp only [twistedFace, if_neg hi, Equiv.coe_fn_mk, map_mul]
          rw [psi.facePositive n i (Nat.pos_of_ne_zero hi) p.2]
      degeneracy := fun n i p => by
        simp only [twistedDegeneracy, Equiv.coe_fn_mk, map_mul]
        rw [psi.degeneracy n i p.2] }, fun n p => rfl⟩
  · intro e
    have key : ∀ (n : ℕ) (p : TwistedPoint G X n),
        e.map n p = (p.1 * (e.map n (1, p.2)).1, p.2) := by
      intro n p
      have h := e.equivariant n p.1 (1, p.2)
      have hb := e.overBase n (1, p.2)
      simp only [twistedLeft, mul_one] at h
      rw [h]
      ext
      · rfl
      · exact hb
    refine ⟨{
      value := fun n x => (e.map n (1, x)).1
      faceZero := fun n x => ?_
      facePositive := fun n i hi x => ?_
      degeneracy := fun n i x => ?_ }, key⟩
    · have h := e.face n 0 (1, x)
      rw [key n, key (n + 1) (1, x)] at h
      simp only [twistedFace, Fin.val_zero, ↓reduceIte, map_one, one_mul, Prod.mk.injEq] at h
      exact h.1.symm
    · have h := e.face n i (1, x)
      have hne : i.val ≠ 0 := Nat.pos_iff_ne_zero.mp hi
      rw [key n, key (n + 1) (1, x)] at h
      simp only [twistedFace, if_neg hne, map_one, one_mul, Prod.mk.injEq] at h
      exact h.1.symm
    · have h := e.degeneracy n i (1, x)
      rw [key (n + 1), key n (1, x)] at h
      simp only [twistedDegeneracy, map_one, one_mul, Prod.mk.injEq] at h
      exact h.1.symm
