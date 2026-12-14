-- Prove2me | solution 1 for DERAggregation.MarketPower.eq_58
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:13.598211+00:00
-- url     : https://prove2.me/submissions/61780925-f3d2-42a1-a5d9-5b4e1526c7c0

import Mathlib
import Definitions.hex_2f.hex_db.Def_DERAggregation_MarketPower_Setting

open Finset DERAggregation.MarketPower

private theorem response_iff {ι : Type*} (a b C : ι → ℝ) (lam : ℝ) (i : ι) (x : ℝ)
    (ha : 2 * a i < 0) :
    IsRespP a b C lam i x ↔ -C i < x ∧ x = -C i + (lam - b i) / (2 * a i) := by
  rw [← sub_eq_iff_eq_add', eq_div_iff ha.ne]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    have hm : IsLocalMax (fun t => u a b i (C i + t) - lam * t) x :=
      (lt_mem_nhds hx).mono hmax
    have hd := (hasDerivAt_id' x).const_add (C i)
    have hzero := hm.hasDerivAt_eq_zero
      ((((hd.pow 2).const_mul (a i)).add (hd.const_mul (b i))).sub
        ((hasDerivAt_id' x).const_mul lam))
    norm_num at hzero
    linarith only [hzero]
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun t _ => ?_⟩
    have hlam : lam = 2 * a i * (C i + x) + b i := by linarith only [heq]
    rw [hlam]
    unfold u
    have hneg : a i ≤ 0 := by linarith only [ha]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg (t - x))]

theorem solution {ι : Type*} [Fintype ι] (a b C : ι → ℝ) (α : ℝ) (N : ℕ)
    (h5 : Assumption5 a b C α N) (y : ℝ) (hy : 0 ≤ y) (lam : ℝ) (z : ι → ℝ) :
    ClearsP a b C y lam z ↔
      (lam = (y + (∑ i, C i) + (∑ i, b i / (2 * a i))) / (∑ i, 1 / (2 * a i)) ∧
        ∀ i, z i = -C i + (lam - b i) / (2 * a i)) := by
  obtain ⟨ha, _, _, _, h1, _, j, _⟩ := h5
  have h2a (i : ι) : 2 * a i < 0 := mul_neg_of_pos_of_neg zero_lt_two (ha i)
  have hden : (∑ i, 1 / (2 * a i)) < 0 :=
    sum_neg (fun i _ => div_neg_of_pos_of_neg one_pos (h2a i)) ⟨j, mem_univ j⟩
  have balance (hz : ∀ i, z i = -C i + (lam - b i) / (2 * a i)) :
      (∑ i, z i) = y ↔
        lam = (y + (∑ i, C i) + (∑ i, b i / (2 * a i))) / (∑ i, 1 / (2 * a i)) := by
    have hs : (∑ i, z i) =
        -(∑ i, C i) + (lam * (∑ i, 1 / (2 * a i)) - ∑ i, b i / (2 * a i)) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hz i, sub_div, ← mul_div_assoc, mul_one]
    rw [hs, eq_div_iff hden.ne]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨hresp, hsum⟩
    have hz := fun i => ((response_iff a b C lam i (z i) (h2a i)).mp (hresp i)).2
    exact ⟨(balance hz).mp hsum, hz⟩
  · rintro ⟨hprice, hz⟩
    refine ⟨fun i => ?_, (balance hz).mpr hprice⟩
    have hlt : lam < b i := by
      rw [hprice]
      exact lt_of_le_of_lt (div_le_div_of_nonpos_of_le hden.le
        (add_le_add_left (le_add_of_nonneg_left hy) _)) (h1 i)
    apply (response_iff a b C lam i (z i) (h2a i)).mpr
    refine ⟨?_, hz i⟩
    rw [hz i]
    exact lt_add_of_pos_right _ (div_pos_of_neg_of_neg (sub_neg.mpr hlt) (h2a i))
