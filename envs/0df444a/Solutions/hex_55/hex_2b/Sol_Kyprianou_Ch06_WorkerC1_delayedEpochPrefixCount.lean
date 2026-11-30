-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:19:49.199915+00:00
-- url     : https://prove2.me/submissions/dab29bf3-084b-42a6-8b8c-2e45693b4704

import Mathlib
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1)) :
    ∀ (t : NNReal) (i : Nat),
      x i ≤ (t : WithTop NNReal) ↔ i < {j : Nat | x j ≤ (t : WithTop NNReal)}.ncard := by
  have hmono : Monotone x :=
    monotone_nat_of_le_succ fun i => (le_add_of_nonneg_right (zero_le : 0 ≤ (d : WithTop NNReal))).trans (hstep i)
  have hbound (i : Nat) : (((i : NNReal) * d : NNReal) : WithTop NNReal) ≤ x i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]
      exact (add_le_add_left ih _).trans (hstep i)
  intro t i
  have hex : ∃ k : Nat, ¬ x k ≤ (t : WithTop NNReal) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (t / d)
    have ht : t < (k : NNReal) * d := (div_lt_iff₀ hd).mp hk
    exact ⟨k,fun h => (not_lt_of_ge (WithTop.coe_le_coe.mp ((hbound k).trans h))) ht⟩
  let k := Nat.find hex
  have he : {j : Nat | x j ≤ (t : WithTop NNReal)} = Iio k := by
    ext j
    change x j ≤ (t : WithTop NNReal) ↔ j < k
    constructor
    · intro hj
      by_contra! hkj
      exact Nat.find_spec hex ((hmono hkj).trans hj)
    · intro hj
      exact not_not.mp (Nat.find_min hex hj)
  rw [he,ncard_Iio_nat]
  exact Set.ext_iff.mp he i
