-- Prove2me | solution 1 for CleveDiVincenzo.Schumacher.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:44:32.468269+00:00
-- url     : https://prove2.me/submissions/90ded010-e0b8-4494-88d1-11ad6a1ff013

import Mathlib
import Definitions.hex_ac.hex_15.Def_CleveDiVincenzo_Schumacher_schumacher

open CleveDiVincenzo.Schumacher

lemma weight_eq_of_lt {x N : ℕ} (hx : x < 2 ^ N) :
    weight x = ((List.range N).filter fun k => x.testBit k).length := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp [weight]
  have hM : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hle : Nat.log2 x + 1 ≤ N := (Nat.log2_lt (by omega)).2 hx
  clear hx
  unfold weight
  induction N, hle using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [ih, List.range_succ, List.filter_append, List.length_append]
    have : x.testBit N = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hN))
    simp [this]

lemma weight_two_pow_add {k z : ℕ} (hz : z < 2 ^ k) : weight (2 ^ k + z) = weight z + 1 := by
  rw [weight_eq_of_lt (N := k + 1) (by rw [pow_succ]; omega), weight_eq_of_lt hz,
    List.range_succ, List.filter_append, List.length_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [Nat.testBit_two_pow_add_gt hi]
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hz]

lemma card_weight (k : ℕ) : ∀ m, ((Finset.range (2 ^ k)).filter fun z => weight z = m).card =
    k.choose m := by
  induction k with
  | zero => intro m; rcases m with _ | m <;> simp [Finset.range_one, Finset.filter_singleton, weight]
  | succ k ih =>
    intro m
    rw [Finset.card_filter, pow_succ, mul_two, Finset.sum_range_add, ← Finset.card_filter, ih]
    have : ∀ z ∈ Finset.range (2 ^ k), (if weight (2 ^ k + z) = m then 1 else 0) =
        (if weight z + 1 = m then 1 else 0) := fun z hz => by
      rw [weight_two_pow_add (Finset.mem_range.1 hz)]
    rw [Finset.sum_congr rfl this, ← Finset.card_filter]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_right_cancel_iff, ih, Nat.choose_succ_succ']; omega

lemma index_eq {M x : ℕ} (hx : x ≤ 2 ^ M) :
    index M x = ((Finset.range x).filter fun z => weight z = weight x).card := by
  unfold index
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem solution (n p x' : ℕ) (hp : p < n) (hx' : x' < 2 ^ (n - p - 1)) :
    let x := 2 ^ (n - p - 1) + x'
    CleveDiVincenzo.Schumacher.index n x =
      (n - p - 1).choose (CleveDiVincenzo.Schumacher.weight x) +
        CleveDiVincenzo.Schumacher.index (n - p - 1) x' := by
  intro x
  have hn : 2 ^ (n - p - 1) + x' ≤ 2 ^ n := by
    have : 2 ^ (n - p - 1) * 2 ≤ 2 ^ n := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hw : weight x = weight x' + 1 := weight_two_pow_add hx'
  rw [index_eq hn, index_eq hx'.le, ← card_weight (n - p - 1), Finset.card_filter,
    Finset.sum_range_add, ← Finset.card_filter]
  have : ∀ z ∈ Finset.range x', (if weight (2 ^ (n - p - 1) + z) = weight x then 1 else 0) =
      (if weight z = weight x' then 1 else 0) := fun z hz => by
    rw [weight_two_pow_add ((Finset.mem_range.1 hz).trans hx'), hw]
    simp
  rw [Finset.sum_congr rfl this, ← Finset.card_filter]
