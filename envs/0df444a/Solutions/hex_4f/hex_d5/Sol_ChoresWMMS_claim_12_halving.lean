-- Prove2me | solution 1 for ChoresWMMS.claim_12_halving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:25:35.62243+00:00
-- url     : https://prove2.me/submissions/c5b1d06b-7d84-4ee5-bfb4-67de7d071968

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

open ChoresWMMS Finset

namespace C12H

theorem roundDown_bounds (w₁ x : ℝ) (hw : 0 < w₁) (hx : 0 ≤ x) :
    0 ≤ roundDownCost w₁ x ∧ roundDownCost w₁ x ≤ x ∧ x ≤ 2 * roundDownCost w₁ x := by
  unfold roundDownCost
  rcases hx.lt_or_eq with hx' | hx'
  · rw [if_neg hx'.ne']
    set y := x / w₁ with hy
    have hy0 : 0 < y := div_pos hx' hw
    set L := Real.logb (1 / 2) y
    set q := ⌈L⌉
    have hL : (2 : ℝ) ^ L = y⁻¹ := by
      have h1 : ((1 : ℝ) / 2) ^ L = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
      rw [one_div, Real.inv_rpow (by norm_num)] at h1
      rw [← h1, inv_inv]
    have hq : (2 : ℝ) ^ q = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_intCast 2 q).symm
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    have hle : (2 : ℝ) ^ L ≤ 2 ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil L)
    have hlt : (2 : ℝ) ^ (q : ℝ) < 2 ^ (L + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one L)
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hlt
    rw [← hq, hL] at hle
    rw [← hq, hL] at hlt
    have hyW : y⁻¹ = w₁ / x := by rw [hy, inv_div]
    rw [hyW] at hle hlt
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ h2q]
      rw [div_le_iff₀ hx'] at hle
      linarith
    · rw [mul_div_assoc', le_div_iff₀ h2q]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hx'] at hlt
      linarith
  · subst hx'; simp


end C12H

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) (qs : N → N → List ℕ)
    (A : RoundedItems N M qs → N) (i : N) :
    (∀ e : M, 0 ≤ (roundValues I qs).v i (Sum.inl e) ∧
      (roundValues I qs).v i (Sum.inl e) ≤ I.v i e ∧
      I.v i e ≤ 2 * (roundValues I qs).v i (Sum.inl e)) ∧
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤
      2 * ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), (roundValues I qs).v i (Sum.inl e) ∧
    ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), (roundValues I qs).v i (Sum.inl e) ≤
      (roundValues I qs).cost i (bundle A i) := by
  have hW : 0 < wmax I := by
    obtain ⟨j⟩ := ‹Nonempty N›
    exact lt_of_lt_of_le (hI.1 j) (Finset.le_sup' I.w (Finset.mem_univ j))
  have hb : ∀ e : M, 0 ≤ (roundValues I qs).v i (Sum.inl e) ∧
      (roundValues I qs).v i (Sum.inl e) ≤ I.v i e ∧
      I.v i e ≤ 2 * (roundValues I qs).v i (Sum.inl e) := fun e =>
    C12H.roundDown_bounds (wmax I) (I.v i e) hW (hI.2 i e)
  refine ⟨hb, ?_, ?_⟩
  · unfold Instance.cost
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hb e).2.2
  · unfold Instance.cost bundle
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
    have : 0 ≤ ∑ x : (Σ p : N × N, Fin (qs p.1 p.2).length),
        if A (Sum.inr x) = i then (roundValues I qs).v i (Sum.inr x) else 0 := by
      refine Finset.sum_nonneg fun x _ => ?_
      obtain ⟨⟨i', j⟩, t⟩ := x
      split_ifs
      · show 0 ≤ (if i' = i then wmax I / (2 : ℝ) ^ ((qs i' j).get t) else 0)
        split_ifs <;> positivity
      · exact le_refl 0
    linarith
