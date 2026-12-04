-- Prove2me | solution 1 for MaxEntSampling.maclaurin_step
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:17:28.047026+00:00
-- url     : https://prove2.me/submissions/96fb4e0f-7120-44e9-ae2c-ebf77a4044c4

import Mathlib
import Definitions.hex_0b.hex_8a.Def_MaxEntSampling_feasD
import Definitions.hex_9d.hex_32.Def_MaxEntSampling_esymm

open Finset

namespace MaclaurinAux

lemma bernoulli_aux (k : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    a ^ k * ((k + 1) * u - k * a) ≤ u ^ (k + 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases k with _ | k
    · simp
    · simp; positivity
  · have hb : (-2 : ℝ) ≤ u / a - 1 := by
      have : 0 ≤ u / a := div_nonneg hu ha.le
      linarith
    have h := one_add_mul_le_pow hb (k + 1)
    have h2 : (1 : ℝ) + (u / a - 1) = u / a := by ring
    rw [h2, div_pow] at h
    have hak : 0 < a ^ (k + 1) := pow_pos ha _
    rw [le_div_iff₀ hak] at h
    have e : (1 + ((k + 1 : ℕ) : ℝ) * (u / a - 1)) * a ^ (k + 1) =
        a ^ k * ((k + 1) * u - k * a) := by
      field_simp
      push_cast
      ring
    linarith

lemma choose_real (m k : ℕ) :
    ((m.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
  rcases le_or_gt k m with h | h
  · have := Nat.choose_succ_right_eq m k
    have h' : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub h] at h'
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma esymm_insert {ι : Type*} [DecidableEq ι] (x : ι → ℝ) {a : ι} {T : Finset ι}
    (haT : a ∉ T) (k : ℕ) :
    ∑ S ∈ (insert a T).powersetCard (k + 1), ∏ i ∈ S, x i =
      ∑ S ∈ T.powersetCard (k + 1), ∏ i ∈ S, x i +
        x a * ∑ S ∈ T.powersetCard k, ∏ i ∈ S, x i := by
  rw [powersetCard_succ_insert haT, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    have : a ∉ S := fun h => haT ((mem_powersetCard.1 hS).1 h)
    rw [prod_insert this]
  · intro S hS S' hS' h
    have h1 : a ∉ S := fun h => haT ((mem_powersetCard.1 (mem_coe.1 hS)).1 h)
    have h2 : a ∉ S' := fun h => haT ((mem_powersetCard.1 (mem_coe.1 hS')).1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨S', _, rfl⟩ := mem_image.1 hS'
    exact haT ((mem_powersetCard.1 hS).1 (mem_insert_self a S'))

lemma key {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (T : Finset ι) :
    ∀ s : ℕ, (∑ S ∈ T.powersetCard s, ∏ i ∈ S, x i) * (T.card : ℝ) ^ s ≤
      (T.card.choose s : ℝ) * (∑ i ∈ T, x i) ^ s := by
  induction T using Finset.induction_on with
  | empty =>
    intro s
    rcases s with _ | s <;> simp
  | insert a T haT ih =>
    intro s
    rcases s with _ | k
    · simp
    rw [esymm_insert x haT, card_insert_of_notMem haT, sum_insert haT]
    by_cases hT : T = ∅
    · subst hT
      rcases k with _ | k
      · rw [powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < 1)]; simp
      · rw [powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < k + 1 + 1),
          powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < k + 1)]
        simp only [sum_empty, mul_zero, add_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx a) _)
    have hm : 0 < T.card := card_pos.2 (nonempty_iff_ne_empty.2 hT)
    set m := T.card
    set E1 := ∑ S ∈ T.powersetCard (k + 1), ∏ i ∈ S, x i
    set E0 := ∑ S ∈ T.powersetCard k, ∏ i ∈ S, x i
    set A := ∑ i ∈ T, x i
    set t := x a
    have ht0 : 0 ≤ t := hx a
    have hA0 : 0 ≤ A := sum_nonneg fun i _ => hx i
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    set α := A / m
    set u := (t + A) / ((m : ℝ) + 1)
    have hα0 : 0 ≤ α := div_nonneg hA0 hmR.le
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hA : A = m * α := by simp only [α]; field_simp
    have htu : t = ((m : ℝ) + 1) * u - m * α := by
      rw [← hA]; simp only [u]; field_simp; ring
    have h1 : E1 * (m : ℝ) ^ (k + 1) ≤ (m.choose (k + 1) : ℝ) * A ^ (k + 1) := ih (k + 1)
    have h0 : E0 * (m : ℝ) ^ k ≤ (m.choose k : ℝ) * A ^ k := ih k
    clear_value u α E1 E0 A t
    rw [hA, mul_pow] at h1 h0
    have hE1 : E1 ≤ (m.choose (k + 1) : ℝ) * α ^ (k + 1) := by
      have hp : (0 : ℝ) < (m : ℝ) ^ (k + 1) := pow_pos hmR _
      nlinarith
    have hE0 : E0 ≤ (m.choose k : ℝ) * α ^ k := by
      have hp : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmR _
      nlinarith
    have hc := choose_real m k
    have hc2 : ((m + 1).choose (k + 1) : ℝ) * (k + 1) = ((m : ℝ) + 1) * m.choose k := by
      have := Nat.add_one_mul_choose_eq m k
      have h' : (((m + 1) * m.choose k : ℕ) : ℝ) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := by
        rw [this]
      push_cast at h'
      linarith
    have hB := bernoulli_aux k hα0 hu0
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hc0 : (0 : ℝ) ≤ m.choose k := by positivity
    have hM : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (k + 1) := by positivity
    push_cast
    rw [← mul_le_mul_iff_of_pos_right hk]
    calc (E1 + t * E0) * ((m : ℝ) + 1) ^ (k + 1) * (k + 1)
        ≤ ((m.choose (k + 1) : ℝ) * (k + 1) * α ^ (k + 1) + (k + 1) * t * (m.choose k * α ^ k)) *
            ((m : ℝ) + 1) ^ (k + 1) := by
          have : (E1 + t * E0) * (k + 1) ≤
              (m.choose (k + 1) : ℝ) * (k + 1) * α ^ (k + 1) + (k + 1) * t * (m.choose k * α ^ k) := by
            nlinarith [mul_le_mul_of_nonneg_left hE0 ht0]
          nlinarith
      _ = (m.choose k : ℝ) * ((m : ℝ) + 1) ^ (k + 1) * ((m : ℝ) + 1) *
            (α ^ k * ((k + 1) * u - k * α)) := by
          rw [hc, htu]; ring
      _ ≤ (m.choose k : ℝ) * ((m : ℝ) + 1) ^ (k + 1) * ((m : ℝ) + 1) * u ^ (k + 1) := by
          gcongr
      _ = ((m + 1).choose (k + 1) : ℝ) * (t + A) ^ (k + 1) * (k + 1) := by
          have htA : t + A = ((m : ℝ) + 1) * u := by rw [htu, hA]; ring
          rw [htA, mul_pow]
          linear_combination (-((m : ℝ) + 1) ^ (k + 1) * u ^ (k + 1)) * hc2

end MaclaurinAux

theorem solution {n : ℕ} (s : ℕ) (x : Fin n → ℝ) (hx : x ∈ MaxEntSampling.feasD n s) :
    MaxEntSampling.esymm s x ≤ (n.choose s : ℝ) * ((s : ℝ) / n) ^ s := by
  obtain ⟨hsum, hbox⟩ := hx
  have h := MaclaurinAux.key x (fun i => (hbox i).1) univ s
  simp only [card_univ, Fintype.card_fin, hsum] at h
  unfold MaxEntSampling.esymm PropVolSampling.Reduction.xPow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (s : ℝ) = 0 := by simpa using hsum.symm
    have hs : s = 0 := by exact_mod_cast this
    subst hs; simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hnR _)]
    exact h
