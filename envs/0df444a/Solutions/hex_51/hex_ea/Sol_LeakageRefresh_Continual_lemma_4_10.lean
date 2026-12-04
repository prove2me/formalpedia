-- Prove2me | solution 1 for LeakageRefresh.Continual.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:41:30.77781+00:00
-- url     : https://prove2.me/submissions/929ec7bb-8903-4dcb-8690-d98f299a8c8d

import Mathlib
import Definitions.hex_84.hex_9d.Def_LeakageRefresh_Continual_Encoding
import Definitions.hex_a1.hex_ce.Def_LeakageRefresh_Continual_Tables

/-!
Informal proof.
* `|GL_n(F₂)| = ∏_{i<n} (2ⁿ − 2ⁱ)` (Mathlib `Matrix.card_GL_field`) and the invertible matrices
  are exactly the images of `GL`, so the fraction is `∏_{i<n} (1 − 2^{i−n}) = ∏_{j=1}^n (1 − 2^{−j})`.
* By induction for `n ≥ 2`: `∏_{j=1}^n (1 − 2^{−j}) ≥ 3/8 · (3/4 + 2^{−n}) > 9/32 > 1/4`.
* `∑_{M ∈ GL} g(M) ≤ ∑_A g(A)` for `g ≥ 0`, and `|Mat| / |GL| < 4`.
-/

open LeakageRefresh.Continual

lemma lr410_prod_lower (n : ℕ) (hn : 2 ≤ n) :
    (3 / 8 : ℝ) * (3 / 4 + (1 / 2) ^ n) ≤ ∏ j ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ j) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.prod_Icc_succ_top]
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hx : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hx2 : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 4 := by norm_num
    have h1 : (0 : ℝ) ≤ 1 - (1 / 2) ^ (k + 1) := by rw [pow_succ]; nlinarith
    calc (3 / 8 : ℝ) * (3 / 4 + (1 / 2) ^ (k + 1))
        ≤ (3 / 8) * (3 / 4 + (1 / 2) ^ k) * (1 - (1 / 2) ^ (k + 1)) := by
          rw [pow_succ]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih h1

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => IsUnit A)).card : ℝ) /
        (Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ (-(j : ℤ))) ∧
    1 / 4 < ∏ j ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ (-(j : ℤ))) ∧
    ∀ g : Matrix (Fin n) (Fin n) (ZMod 2) → ℝ, (∀ A, 0 ≤ g A) →
      avg (fun M : InvMatr n => g (M : Matrix (Fin n) (Fin n) (ZMod 2))) ≤ 4 * avg g := by
  classical
  have hzp : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2) ^ j := by
    intro j; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  simp only [hzp]
  set P := ∏ j ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ j) with hP
  -- the invertible matrices are the image of GL
  have himg : Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => IsUnit A) =
      Finset.univ.map ⟨fun M : InvMatr n => (M : Matrix (Fin n) (Fin n) (ZMod 2)),
        Units.val_injective⟩ := by
    ext A; simp [IsUnit, eq_comm]
  have hGL : (Fintype.card (InvMatr n) : ℝ) = ∏ i : Fin n, ((2 : ℝ) ^ n - 2 ^ (i : ℕ)) := by
    have := Matrix.card_GL_field (𝔽 := ZMod 2) n
    rw [Nat.card_eq_fintype_card, ZMod.card] at this
    rw [this, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) i.isLt.le)]
    push_cast; ring
  have hMat : (Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ) = ((2 : ℝ) ^ n) ^ n := by
    rw [Fintype.card_eq_nat_card]
    change ((Nat.card (Fin n → Fin n → ZMod 2) : ℕ) : ℝ) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin]
    push_cast; ring
  have hratio : (Fintype.card (InvMatr n) : ℝ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ) = P := by
    rw [hGL, hMat, show ((2 : ℝ) ^ n) ^ n = ∏ _i : Fin n, (2 : ℝ) ^ n by simp,
      ← Finset.prod_div_distrib, Fin.prod_univ_eq_prod_range
      (fun i => ((2 : ℝ) ^ n - 2 ^ i) / 2 ^ n), hP]
    refine Finset.prod_nbij' (fun i => n - i) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : (2 : ℝ) ^ n = 2 ^ i * 2 ^ (n - i) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℝ) < 2 ^ (n - i) := by positivity
      rw [h2, one_div_pow]
      field_simp
  have hcardF : ((Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => IsUnit A)).card : ℝ)
      = Fintype.card (InvMatr n) := by
    rw [himg, Finset.card_map, Finset.card_univ]
  have hlow : 1 / 4 < P := by
    have := lr410_prod_lower n hn
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  refine ⟨by rw [hcardF, hratio], hlow, ?_⟩
  intro g hg
  have hMpos : (0 : ℝ) < Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) := by
    rw [hMat]; positivity
  have hGpos : (0 : ℝ) < Fintype.card (InvMatr n) := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ M : InvMatr n, g (M : Matrix (Fin n) (Fin n) (ZMod 2)) ≤ ∑ A, g A := by
    have : ∑ M : InvMatr n, g (M : Matrix (Fin n) (Fin n) (ZMod 2)) =
        ∑ A ∈ Finset.univ.map ⟨fun M : InvMatr n => (M : Matrix (Fin n) (Fin n) (ZMod 2)),
          Units.val_injective⟩, g A := by
      rw [Finset.sum_map]; rfl
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun A _ _ => hg A)
  have hS : 0 ≤ ∑ A, g A := Finset.sum_nonneg fun A _ => hg A
  unfold avg
  have hG4 : (Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ) ≤
      4 * Fintype.card (InvMatr n) := by
    have h := hratio
    rw [div_eq_iff hMpos.ne'] at h
    nlinarith
  rw [inv_mul_le_iff₀ hGpos]
  calc ∑ M : InvMatr n, g (M : Matrix (Fin n) (Fin n) (ZMod 2)) ≤ ∑ A, g A := hsum
    _ = (Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ) *
        ((Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ)⁻¹ * ∑ A, g A) := by
          field_simp
    _ ≤ (4 * Fintype.card (InvMatr n)) *
        ((Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) : ℝ)⁻¹ * ∑ A, g A) :=
          mul_le_mul_of_nonneg_right hG4 (by positivity)
    _ = _ := by ring
