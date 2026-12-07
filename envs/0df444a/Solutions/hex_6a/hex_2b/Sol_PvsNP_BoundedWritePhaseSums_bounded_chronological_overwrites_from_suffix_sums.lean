-- Prove2me | solution 1 for PvsNP.BoundedWritePhaseSums.bounded_chronological_overwrites_from_suffix_sums
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T14:37:37.840578+00:00
-- url     : https://prove2.me/submissions/a706a53a-c2a3-4906-9eb1-9f68c72dcf41

import Mathlib

set_option autoImplicit false

namespace PvsNP.BoundedWritePhaseSums

/-- On a bounded nonnegative integer domain, this polynomial detects zero
without a separate last-write announcement. -/
def zeroWeight (bound count : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 bound, (1 - (count : ℚ) / (i : ℚ))

theorem zeroWeight_zero (bound : ℕ) : zeroWeight bound 0 = 1 := by
  simp [zeroWeight]

theorem zeroWeight_positive {bound count : ℕ} (positive : 0 < count) (within : count ≤ bound) :
    zeroWeight bound count = 0 := by
  unfold zeroWeight
  apply Finset.prod_eq_zero (i := count)
  · exact Finset.mem_Icc.mpr ⟨positive, within⟩
  · rw [div_self (by exact_mod_cast (Nat.ne_of_gt positive)), sub_self]

/-- An absent update preserves the old value. A present zero is
an actual write, which can erase a previous nonblank value. -/
def writes : List (Option ℚ) → ℕ
  | [] => 0
  | none :: tail => writes tail
  | some _ :: tail => writes tail + 1

/-- Each present value is multiplied by the zero test on its strict suffix. -/
def score (bound : ℕ) : List (Option ℚ) → ℚ
  | [] => 0
  | none :: tail => score bound tail
  | some value :: tail => value * zeroWeight bound (writes tail) + score bound tail

def replay (initial : ℚ) (events : List (Option ℚ)) : ℚ :=
  events.foldl (fun old update => update.getD old) initial

theorem writes_eq_filter (events : List (Option ℚ)) :
    writes events = (events.filter Option.isSome).length := by
  induction events with
  | nil => rfl
  | cons e tail ih => cases e <;> simp [writes, ih]

/-- Each summand is selected by its time and the count of writes at later
times. This form uses ordinary sum projection of weighted digit programs. -/
theorem score_time_sum (bound : ℕ) (events : List (Option ℚ)) :
    score bound events =
      ((List.range events.length).map (fun i =>
        (events[i]?.join).getD 0 *
          zeroWeight bound (writes (events.drop (i+1))))).sum := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.join_some,
      List.drop_succ_cons, List.getElem?_cons_succ]
    cases e <;> simp [score, ih]

/-- This implements the chronological last-write rule. The construction uses
any fixed bound on the number of writes, independent of the interval length. -/
theorem exact_phase (bound : ℕ) (events : List (Option ℚ)) (initial : ℚ)
    (within : writes events ≤ bound) :
    initial * zeroWeight bound (writes events) + score bound events = replay initial events := by
  induction events generalizing initial with
  | nil => simp [writes, score, replay, zeroWeight_zero]
  | cons event tail ih =>
    cases event with
    | none =>
      exact ih initial within
    | some value =>
      have hwhole : 0 < writes (some value :: tail) := by simp [writes]
      have htail : writes tail ≤ bound := by
        change writes tail + 1 ≤ bound at within
        omega
      rw [zeroWeight_positive hwhole within, mul_zero, zero_add]
      exact ih value htail

/-- The local summary may keep just the incoming value on cells with no write.
This join is exact even when the two halves have different bounds. -/
theorem joined_phases (first second : List (Option ℚ)) (initial : ℚ) (p q : ℕ)
    (firstCap : writes first ≤ p) (secondCap : writes second ≤ q) :
    (initial * zeroWeight p (writes first) + score p first) *
        zeroWeight q (writes second) + score q second =
      replay initial (first ++ second) := by
  rw [exact_phase p first initial firstCap, exact_phase q second _ secondCap]
  simp [replay, List.foldl_append]

/-- An inverse field for nonzero counts can replace the fixed multiplicity
cap when it has a succinct representation. The two identities force the
zero indicator for every field element. -/
theorem zero_of_inverse {K : Type*} [Field K] [DecidableEq K] (count zero inverse : K)
    (kills : count * zero = 0) (covers : count * inverse = 1 - zero) :
    zero = (if count = 0 then 1 else 0) := by
  classical
  by_cases h : count = 0
  · have e : 1 - zero = 0 := by simpa [h] using covers.symm
    simpa [h] using (sub_eq_zero.mp e).symm
  · simpa [h] using (mul_eq_zero.mp kills).resolve_left h

end PvsNP.BoundedWritePhaseSums

open PvsNP.BoundedWritePhaseSums

theorem solution (bound : ℕ) (events : List (Option ℚ)) (initial : ℚ)
    (within : (events.filter Option.isSome).length ≤ bound) :
    let zeroWeight := fun (count : ℕ) =>
      ∏ i ∈ Finset.Icc 1 bound, (1 - (count : ℚ) / (i : ℚ))
    let sumOfWrites := ((List.range events.length).map (fun s =>
      (events[s]?.join).getD 0 *
        zeroWeight (((events.drop (s+1)).filter Option.isSome).length))).sum
    initial * zeroWeight ((events.filter Option.isSome).length) + sumOfWrites =
      events.foldl (fun old update => update.getD old) initial := by
  dsimp only
  simp_rw [← writes_eq_filter] at within ⊢
  simpa only [replay, score_time_sum, zeroWeight] using exact_phase bound events initial within

#print axioms solution
