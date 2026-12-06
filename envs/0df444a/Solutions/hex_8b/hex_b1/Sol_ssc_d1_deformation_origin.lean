-- Prove2me | solution 1 for ssc_d1_deformation_origin
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.092017+00:00
-- url     : https://prove2.me/submissions/c91e04e2-b13a-438c-ac9f-f8af0f698d7c

import Definitions.hex_3c.hex_0b.Def_SscDeformation


theorem solution {R : Type} [CommRing R] {n : ℕ} (A B : (Fin n → Bool) → R) :
    Ssc.D1.deformation A B (fun i j => if i = j then 1 else 0) =
      Finset.univ.sum (fun x => A x * B x) := by
  classical
  have wire (x : Fin n → Bool) (i : Fin n) :
      Finset.univ.sum (fun j => (if i = j then (1:R) else 0) * (if x j then 1 else 0)) =
        if x i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ diff
      simp [diff.symm]
    · simp
  have selectBit (a b : Bool) : Ssc.D1.selector (R := R) a (if b then 1 else 0) =
      if a = b then 1 else 0 := by cases a <;> cases b <;> simp [Ssc.D1.selector]
  unfold Ssc.D1.deformation
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [wire, selectBit]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have mismatch : ∃ i, y i ≠ x i := by
      by_contra! agree
      exact hy (funext agree)
    obtain ⟨i,hi⟩ := mismatch
    have zero : Finset.univ.prod (fun j => if y j = x j then (1:R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [zero]
  · simp
