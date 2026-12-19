-- Prove2me | solution 1 for PrimeGap186.trial_packed_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:55:02.960426+00:00
-- url     : https://prove2.me/submissions/ec320206-7e0f-42e0-91bf-3b04c6a75210

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_f7.hex_df.Thm_PrimeGap186_trial_packed_digit
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 1500000 in
theorem solution (N m r B : ℕ) (hr : r < N) (w : Fin m → ℕ) (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range N, a e i) * (∑ j ∈ Finset.range N, b e j)
    let pack := fun v : ℕ → ℕ => ∑ i ∈ Finset.range N, v i * B^i
    mass < B →
    (∑ e, w e * pack (a e) * pack (b e)) / B^r % B =
      ∑ e, w e * ∑ i ∈ Finset.range (r+1), a e i * b e (r-i) := by
  intro mass pack hm
  let R := Finset.range N
  let s := (Finset.univ : Finset (Fin m)) ×ˢ (R ×ˢ R)
  let c := fun p : Fin m × ℕ × ℕ => w p.1 * a p.1 p.2.1 * b p.1 p.2.2
  let d := fun p : Fin m × ℕ × ℕ => p.2.1+p.2.2
  have hc : ∑ p ∈ s, c p < B := by
    unfold s c R
    unfold mass at hm
    simp only [Finset.sum_product,Finset.mul_sum,Finset.sum_mul] at hm ⊢
    refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) hm
    intro e _
    rw [Finset.sum_comm]
  have hp : (∑ e, w e * pack (a e) * pack (b e)) = ∑ p ∈ s, c p * B^(d p) := by
    unfold pack s c d R
    simp only [Finset.sum_product,Finset.mul_sum,Finset.sum_mul,pow_add]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hp,trial_packed_digit s B r c d hc]
  simp only [s,Finset.sum_product,c,d,R,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_of_lt hr)) ?_ ?_
  · intro i hi
    have := Finset.mem_sdiff.mp hi
    simp only [Finset.mem_range] at this
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by omega)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Finset.sum_eq_single_of_mem (r-i) (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega),mul_assoc]
    · intro j _ hj
      exact if_neg (by omega)
