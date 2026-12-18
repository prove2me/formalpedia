-- Prove2me | solution 1 for MatDiffQ.eq_A28
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:54:11.892569+00:00
-- url     : https://prove2.me/submissions/7c84a3c0-76fa-4f3d-9d39-a4ec59a544ab

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ
open Set

section schur

variable {J : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The `(r, j)` block of a matrix on `Fin J × κ`. -/
private def blk (X : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) : Matrix κ κ ℂ :=
  fun u v => X (r, u) (j, v)

private lemma blk_mul (X Y : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) :
    blk (X * Y) r j = ∑ k, blk X r k * blk Y k j := by
  ext u v
  simp only [blk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Schur's test for block matrices. -/
private lemma schur (X : Matrix (Fin J × κ) (Fin J × κ) ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ r, ∑ j, ‖blk X r j‖ ≤ R) (hcol : ∀ j, ∑ r, ‖blk X r j‖ ≤ R) : ‖X‖ ≤ R := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  set f : Fin J × κ → ℂ := v.ofLp with hf
  have hv' : (Matrix.toEuclideanCLM (n := Fin J × κ) (𝕜 := ℂ) X) v = WithLp.toLp 2 (X.mulVec f) := by
    have : v = WithLp.toLp 2 f := (WithLp.toLp_ofLp (p := 2) v).symm
    rw [this]
    exact Matrix.toEuclideanCLM_toLp X f
  rw [hv']
  -- block vectors
  set fb : Fin J → κ → ℂ := fun j u => f (j, u) with hfb
  set vb : Fin J → EuclideanSpace ℂ κ := fun j => WithLp.toLp 2 (fb j) with hvb
  set b : Fin J → Fin J → ℝ := fun r j => ‖blk X r j‖ with hb
  set y : Fin J → ℝ := fun j => ‖vb j‖ with hy
  have hb0 : ∀ r j, 0 ≤ b r j := fun r j => norm_nonneg _
  have hv : ‖v‖ ^ 2 = ∑ j, y j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    congr 1; funext j
    simp only [hy, hvb, EuclideanSpace.norm_sq_eq, hfb, hf]
  set w : Fin J → EuclideanSpace ℂ κ := fun r => ∑ j, WithLp.toLp 2 ((blk X r j).mulVec (fb j)) with hw
  have hXv : ‖(WithLp.toLp 2 (X.mulVec f) : EuclideanSpace ℂ (Fin J × κ))‖ ^ 2 = ∑ r, ‖w r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    congr 1; funext r
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; funext u
    congr 2
    simp only [hw, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blk, hfb]
  have hwr : ∀ r, ‖w r‖ ≤ ∑ j, b r j * y j := by
    intro r
    calc ‖w r‖ ≤ ∑ j, ‖(WithLp.toLp 2 ((blk X r j).mulVec (fb j)) : EuclideanSpace ℂ κ)‖ := norm_sum_le _ _
      _ ≤ ∑ j, b r j * y j := by
          apply Finset.sum_le_sum
          intro j _
          exact Matrix.l2_opNorm_mulVec (blk X r j) (vb j)
  have hcs : ∀ r, (∑ j, b r j * y j) ^ 2 ≤ R * ∑ j, b r j * y j ^ 2 := by
    intro r
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (b r j))
      (fun j => Real.sqrt (b r j) * y j)
    have e1 : ∀ j, Real.sqrt (b r j) * (Real.sqrt (b r j) * y j) = b r j * y j := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (hb0 r j)]
    have e2 : ∀ j, Real.sqrt (b r j) ^ 2 = b r j := fun j => Real.sq_sqrt (hb0 r j)
    have e3 : ∀ j, (Real.sqrt (b r j) * y j) ^ 2 = b r j * y j ^ 2 := by
      intro j; rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right (hrow r)
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hb0 r j) (sq_nonneg _))
  have hsq : ‖(WithLp.toLp 2 (X.mulVec f) : EuclideanSpace ℂ (Fin J × κ))‖ ^ 2 ≤ (R * ‖v‖) ^ 2 := by
    rw [hXv, mul_pow, hv]
    calc ∑ r, ‖w r‖ ^ 2 ≤ ∑ r, (∑ j, b r j * y j) ^ 2 := by
          apply Finset.sum_le_sum; intro r _
          exact pow_le_pow_left₀ (norm_nonneg _) (hwr r) 2
      _ ≤ ∑ r, R * ∑ j, b r j * y j ^ 2 := Finset.sum_le_sum (fun r _ => hcs r)
      _ = R * ∑ j, (∑ r, b r j) * y j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      _ ≤ R * ∑ j, R * y j ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hR
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = R ^ 2 * ∑ j, y j ^ 2 := by rw [← Finset.mul_sum]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

end schur

section helpers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  calc ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n‖ ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / n.factorial := by
        refine Summable.tsum_le_tsum (fun n => ?_) hs (Real.summable_pow_div_factorial ‖X‖)
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simpa using norm_one_le
        · exact norm_pow_le' X hn
    _ = Real.exp ‖X‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma vnorm_eq (y : ι → ℂ) : vnorm y = ‖(EuclideanSpace.equiv ι ℂ).symm y‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  rfl

private lemma vnorm_mulVec_le (P : Matrix ι ι ℂ) (y : ι → ℂ) : vnorm (P *ᵥ y) ≤ ‖P‖ * vnorm y := by
  rw [vnorm_eq, vnorm_eq]
  exact Matrix.l2_opNorm_mulVec P ((EuclideanSpace.equiv ι ℂ).symm y)

private lemma specNorm_eq (A : Matrix ι ι ℂ) : specNorm A = ‖A‖ := rfl

private lemma norm_expT_le (u : ℝ) (A : Matrix ι ι ℂ) : ‖expT u A‖ ≤ Real.exp (|u| * ‖A‖) := by
  unfold expT mexp
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma expT_add (u v : ℝ) (A : Matrix ι ι ℂ) : expT (u + v) A = expT u A * expT v A := by
  unfold expT mexp
  rw [← Matrix.exp_add_of_commute]
  · congr 1
    push_cast
    rw [add_smul]
  · exact (Commute.refl A).smul_left _ |>.smul_right _


end helpers

section inv

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (M R : ℕ)

/-- the system matrix with a general step matrix `V` -/
private noncomputable def Sys : Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q =>
    if p.1 = q.1 then (1 : Matrix ι ι ℂ) p.2 q.2
    else if (p.1 : ℕ) = q.1 + 1 then
      (if (q.1 : ℕ) < M then -V p.2 q.2 else -(1 : Matrix ι ι ℂ) p.2 q.2)
    else 0

/-- its inverse (A19) -/
private noncomputable def Xinv : Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q => if (q.1 : ℕ) ≤ p.1 then (V ^ (min (p.1 : ℕ) M - min (q.1 : ℕ) M)) p.2 q.2 else 0

private lemma blk_Xinv (m n : Fin (M + R)) :
    blk (Xinv V M R) m n = if (n : ℕ) ≤ m then V ^ (min (m : ℕ) M - min (n : ℕ) M) else 0 := by
  ext u v; simp only [blk, Xinv]; split_ifs <;> rfl

private lemma blk_Sys (m k : Fin (M + R)) :
    blk (Sys V M R) m k = (if m = k then 1 else 0) +
      (if (m : ℕ) = k + 1 then (if (k : ℕ) < M then -V else -1) else 0) := by
  ext u v
  simp only [blk, Sys]
  by_cases h1 : m = k
  · subst h1
    have : ¬ ((m : ℕ) = m + 1) := by omega
    simp [this]
  · by_cases h2 : (m : ℕ) = k + 1
    · by_cases h3 : (k : ℕ) < M <;> simp [h1, h2, h3]
    · simp [h1, h2]

private lemma sum_pred (m : Fin (M + R)) (F : Fin (M + R) → Matrix ι ι ℂ) :
    ∑ k : Fin (M + R), (if (m : ℕ) = k + 1 then F k else 0) =
      if h : 1 ≤ (m : ℕ) then F ⟨m - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp only [Fin.val_mk]
      rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      ext
      simp only [Fin.val_mk]
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega)]

private lemma Sys_mul_Xinv : Sys V M R * Xinv V M R = 1 := by
  have hb : ∀ m n : Fin (M + R), blk (Sys V M R * Xinv V M R) m n = if m = n then 1 else 0 := by
    intro m n
    rw [blk_mul]
    simp_rw [blk_Sys, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [sum_pred]
    rw [blk_Xinv]
    by_cases hm : 1 ≤ (m : ℕ)
    · rw [dif_pos hm, blk_Xinv]
      simp only [Fin.val_mk]
      by_cases hmM : (m : ℕ) - 1 < M
      · rw [if_pos hmM]
        by_cases hnm : (n : ℕ) ≤ m - 1
        · have h1 : (n : ℕ) ≤ m := by omega
          have hne : m ≠ n := by intro h; rw [h] at hnm; omega
          rw [if_pos h1, if_pos hnm, if_neg hne]
          have e1 : min (m : ℕ) M - min (n : ℕ) M = (min ((m : ℕ) - 1) M - min (n : ℕ) M) + 1 := by
            have : min (m : ℕ) M = m := min_eq_left (by omega)
            have : min ((m : ℕ) - 1) M = m - 1 := min_eq_left (by omega)
            omega
          rw [e1, _root_.pow_succ', neg_mul, add_neg_cancel]
        · rw [if_neg hnm, mul_zero, add_zero]
          by_cases hnm' : (n : ℕ) = m
          · have : n = m := Fin.ext hnm'
            subst this
            simp
          · have h1 : ¬ (n : ℕ) ≤ m := by omega
            have hne : m ≠ n := by intro h; apply hnm'; rw [h]
            rw [if_neg h1, if_neg hne]
      · rw [if_neg hmM]
        by_cases hnm : (n : ℕ) ≤ m - 1
        · have h1 : (n : ℕ) ≤ m := by omega
          have hne : m ≠ n := by intro h; rw [h] at hnm; omega
          rw [if_pos h1, if_pos hnm, if_neg hne]
          have e1 : min (m : ℕ) M = min ((m : ℕ) - 1) M := by omega
          rw [e1, neg_mul, one_mul, add_neg_cancel]
        · rw [if_neg hnm, mul_zero, add_zero]
          by_cases hnm' : (n : ℕ) = m
          · have : n = m := Fin.ext hnm'
            subst this
            simp
          · have h1 : ¬ (n : ℕ) ≤ m := by omega
            have hne : m ≠ n := by intro h; apply hnm'; rw [h]
            rw [if_neg h1, if_neg hne]
    · rw [dif_neg hm, add_zero]
      have hm0 : (m : ℕ) = 0 := by omega
      by_cases hn : (n : ℕ) ≤ m
      · have : n = m := by ext; omega
        subst this
        simp
      · have hne : m ≠ n := by intro h; apply hn; rw [h]
        rw [if_neg hn, if_neg hne]
  ext p q
  have := congrArg (fun X => X p.2 q.2) (hb p.1 q.1)
  simp only [blk] at this
  rw [this]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [Matrix.one_apply_ne hpq]
    by_cases h1 : p.1 = q.1
    · rw [if_pos h1, Matrix.one_apply_ne]
      intro h2; apply hpq; exact Prod.ext h1 h2
    · rw [if_neg h1]; rfl

end inv

section norms

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (M R : ℕ)

private lemma sum_ite_le_unique {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hf : ∀ a, P a → f a ≤ B)
    (huniq : ∀ a b, P a → P b → a = b) : ∑ a, (if P a then f a else 0) ≤ B := by
  by_cases hex : ∃ a, P a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos ha₀]; exact hf a₀ ha₀
    · intro b _ hb
      rw [if_neg]
      intro hPb; exact hb (huniq b a₀ hPb ha₀)
    · simp
  · push Not at hex
    rw [Finset.sum_eq_zero (fun a _ => by rw [if_neg (hex a)])]
    exact hB0

private lemma norm_ite_le {E : Type} [NormedAddCommGroup E] (P : Prop) [Decidable P] (x : E) :
    ‖(if P then x else 0)‖ = if P then ‖x‖ else 0 := by
  split_ifs <;> simp

private lemma Sys_norm (c : ℝ) (hV : ‖V‖ ≤ c) (hc : 1 ≤ c) : ‖Sys V M R‖ ≤ 1 + c := by
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := norm_one_le
  have hW : ∀ k : Fin (M + R), ‖(if (k : ℕ) < M then -V else -1 : Matrix ι ι ℂ)‖ ≤ c := by
    intro k
    split_ifs
    · rw [norm_neg]; exact hV
    · rw [norm_neg]; linarith
  apply schur _ _ (by linarith)
  · intro m
    calc ∑ k, ‖blk (Sys V M R) m k‖
        ≤ ∑ k, ((if m = k then ‖(1 : Matrix ι ι ℂ)‖ else 0) +
            (if (m : ℕ) = k + 1 then ‖(if (k : ℕ) < M then -V else -1 : Matrix ι ι ℂ)‖ else 0)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [blk_Sys, ← norm_ite_le, ← norm_ite_le]
          exact norm_add_le _ _
      _ ≤ 1 + c := by
          rw [Finset.sum_add_distrib]
          apply add_le_add
          · rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; exact h1
          · apply sum_ite_le_unique _ _ c (by linarith) (fun k _ => hW k)
            intro a b ha hb; ext; omega
  · intro k
    calc ∑ m, ‖blk (Sys V M R) m k‖
        ≤ ∑ m, ((if m = k then ‖(1 : Matrix ι ι ℂ)‖ else 0) +
            (if (m : ℕ) = k + 1 then ‖(if (k : ℕ) < M then -V else -1 : Matrix ι ι ℂ)‖ else 0)) := by
          apply Finset.sum_le_sum
          intro m _
          rw [blk_Sys, ← norm_ite_le, ← norm_ite_le]
          exact norm_add_le _ _
      _ ≤ 1 + c := by
          rw [Finset.sum_add_distrib]
          apply add_le_add
          · rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, if_true]; exact h1
          · apply sum_ite_le_unique _ _ c (by linarith) (fun _ _ => hW k)
            intro a b ha hb; ext; omega

private lemma sum_gtM (B : ℝ) (hB0 : 0 ≤ B) :
    ∑ n : Fin (M + R), (if M < (n : ℕ) then B else 0) ≤ R * B := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if M < n then B else 0) (M + R), Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range M, (if M < x then B else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_neg (by omega)]
  rw [h1, zero_add]
  calc ∑ x ∈ Finset.range R, (if M < M + x then B else 0) ≤ ∑ x ∈ Finset.range R, B :=
        Finset.sum_le_sum (fun x _ => by split_ifs <;> linarith)
    _ = R * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma Xinv_norm (hR : 1 ≤ R) (B S : ℝ) (hB : ∀ k ≤ M, ‖V ^ k‖ ≤ B) (hB0 : 0 ≤ B)
    (hS : ∑ k ∈ Finset.range (M + 1), ‖V ^ k‖ ≤ S) : ‖Xinv V M R‖ ≤ S + R * B := by
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg (fun k _ => norm_nonneg _)) hS
  apply schur _ _ (by positivity)
  · intro m
    set c := min (m : ℕ) M with hc
    have hcM : c ≤ M := min_le_right _ _
    calc ∑ n, ‖blk (Xinv V M R) m n‖
        ≤ ∑ n : Fin (M + R), ((if (n : ℕ) ≤ c then ‖V ^ (c - n)‖ else 0) +
            (if M < (n : ℕ) then B else 0)) := by
          apply Finset.sum_le_sum
          intro n _
          rw [blk_Xinv]
          by_cases hnm : (n : ℕ) ≤ m
          · rw [if_pos hnm]
            by_cases hnM : (n : ℕ) ≤ M
            · have h1 : min (n : ℕ) M = n := min_eq_left hnM
              have h2 : (n : ℕ) ≤ c := le_min hnm hnM
              rw [h1, if_pos h2]
              have : 0 ≤ (if M < (n : ℕ) then B else 0) := by split_ifs <;> linarith
              linarith
            · have h1 : min (n : ℕ) M = M := min_eq_right (by omega)
              have h2 : c = M := min_eq_right (by omega)
              rw [h1, ← hc, h2, Nat.sub_self, if_pos (by omega : M < (n : ℕ))]
              have := hB 0 (Nat.zero_le _)
              have : 0 ≤ (if (n : ℕ) ≤ M then ‖V ^ (M - (n : ℕ))‖ else 0) := by
                split_ifs <;> simp
              linarith
          · rw [if_neg hnm, norm_zero]
            have : 0 ≤ (if (n : ℕ) ≤ c then ‖V ^ (c - n)‖ else 0) := by split_ifs <;> simp
            have : 0 ≤ (if M < (n : ℕ) then B else 0) := by split_ifs <;> linarith
            linarith
      _ ≤ S + R * B := by
          rw [Finset.sum_add_distrib]
          apply _root_.add_le_add _ (sum_gtM M R B hB0)
          rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ c then ‖V ^ (c - n)‖ else 0) (M + R)]
          have hsub : ∑ n ∈ Finset.range (M + R), (if n ≤ c then ‖V ^ (c - n)‖ else 0) =
              ∑ n ∈ Finset.range (c + 1), ‖V ^ (c - n)‖ := by
            rw [← Finset.sum_filter]
            congr 1
            ext n
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨_, h⟩; omega
            · intro h; exact ⟨by omega, by omega⟩
          rw [hsub]
          have hrefl := Finset.sum_range_reflect (fun k => ‖V ^ k‖) (c + 1)
          simp only [Nat.add_sub_cancel] at hrefl
          rw [hrefl]
          refine le_trans ?_ hS
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k _ _; exact norm_nonneg _
  · intro n
    calc ∑ m, ‖blk (Xinv V M R) m n‖
        ≤ ∑ m : Fin (M + R), ((if (n : ℕ) ≤ m ∧ (m : ℕ) ≤ M then ‖V ^ ((m : ℕ) - n)‖ else 0) +
            (if M < (m : ℕ) then B else 0)) := by
          apply Finset.sum_le_sum
          intro m _
          rw [blk_Xinv]
          by_cases hnm : (n : ℕ) ≤ m
          · rw [if_pos hnm]
            by_cases hmM : (m : ℕ) ≤ M
            · have h1 : min (m : ℕ) M = m := min_eq_left hmM
              have h2 : min (n : ℕ) M = n := min_eq_left (by omega)
              rw [h1, h2, if_pos ⟨hnm, hmM⟩]
              have : 0 ≤ (if M < (m : ℕ) then B else 0) := by split_ifs <;> linarith
              linarith
            · rw [if_neg (by omega), if_pos (by omega : M < (m : ℕ)), zero_add]
              exact hB _ (by omega)
          · rw [if_neg hnm, norm_zero, if_neg (by omega), zero_add]
            split_ifs <;> linarith
      _ ≤ S + R * B := by
          rw [Finset.sum_add_distrib]
          apply _root_.add_le_add _ (sum_gtM M R B hB0)
          rw [Fin.sum_univ_eq_sum_range
            (fun m => if (n : ℕ) ≤ m ∧ m ≤ M then ‖V ^ (m - (n : ℕ))‖ else 0) (M + R)]
          rw [← Finset.sum_filter]
          have hset : (Finset.range (M + R)).filter (fun m => (n : ℕ) ≤ m ∧ m ≤ M) =
              Finset.Ico (n : ℕ) (M + 1) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, by omega⟩
          rw [hset, Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
          refine le_trans ?_ hS
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k _ _; exact norm_nonneg _

end norms

section analysis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma expT_cont' (Y : Matrix ι ι ℂ) : Continuous (fun τ : ℝ => expT τ Y) := by
  have h : ∀ u : ℝ, HasDerivAt (fun s => NormedSpace.exp (s • Y)) (NormedSpace.exp (u • Y) * Y) u :=
    fun u => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  have heq : (fun τ : ℝ => expT τ Y) = fun s => NormedSpace.exp (s • Y) := by
    funext s; unfold expT mexp; rw [Complex.coe_smul]
  rw [heq]
  exact continuous_iff_continuousAt.2 (fun u => (h u).continuousAt)

private lemma sum_exp_le (A : Matrix ι ι ℂ) (a t : ℝ) (ha : 0 < a) (hA : ‖A‖ ≤ a) (ht : 0 < t)
    (M : ℕ) (hM : 1 ≤ M) (hMa : t * a ≤ M) :
    (t / M) * ∑ k ∈ Finset.range M, ‖expT (t / M * ((k : ℝ) + 1)) A‖ ≤
      Real.exp 1 * ∫ s in (0 : ℝ)..t, ‖expT s A‖ := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set hs := t / M with hhs
  have hspos : 0 < hs := div_pos ht hMR
  have hsa : hs * a ≤ 1 := by
    rw [hhs, div_mul_eq_mul_div, div_le_one hMR]; exact hMa
  set g : ℝ → ℝ := fun s => ‖expT s A‖ with hg
  have hgc : Continuous g := continuous_norm.comp (expT_cont' A)
  have hpt : ∀ k : ℕ, ∀ s ∈ Icc (hs * k) (hs * (k + 1)),
      ‖expT (hs * ((k : ℝ) + 1)) A‖ ≤ Real.exp 1 * g s := by
    intro k s hsI
    have hsplit : expT (hs * ((k : ℝ) + 1)) A = expT (hs * ((k : ℝ) + 1) - s) A * expT s A := by
      rw [← expT_add]; congr 1; ring
    rw [hsplit]
    refine (norm_mul_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_expT_le _ _).trans (Real.exp_le_exp.mpr ?_)
    have habs : |hs * ((k : ℝ) + 1) - s| ≤ hs := by
      rw [abs_le]; constructor <;> nlinarith [hsI.1, hsI.2]
    calc |hs * ((k : ℝ) + 1) - s| * ‖A‖ ≤ hs * a := mul_le_mul habs hA (norm_nonneg _) hspos.le
      _ ≤ 1 := hsa
  have hpiece : ∀ k : ℕ, hs * ‖expT (hs * ((k : ℝ) + 1)) A‖ ≤
      Real.exp 1 * ∫ s in (hs * k)..(hs * (k + 1)), g s := by
    intro k
    have hle : hs * k ≤ hs * (k + 1) := by nlinarith
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle intervalIntegrable_const
      ((hgc.const_mul (Real.exp 1)).intervalIntegrable _ _) (fun s hsI => hpt k s hsI)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    calc hs * ‖expT (hs * ((k : ℝ) + 1)) A‖
        = (hs * (k + 1) - hs * k) * ‖expT (hs * ((k : ℝ) + 1)) A‖ := by ring
      _ ≤ Real.exp 1 * ∫ s in (hs * k)..(hs * (k + 1)), g s := h
  have hsum : ∑ k ∈ Finset.range M, ∫ s in (hs * k)..(hs * (k + 1)), g s = ∫ s in (0 : ℝ)..t, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => hs * k)
      (n := M) (f := g) (μ := MeasureTheory.volume) (fun k _ => hgc.intervalIntegrable _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero] at h
    rw [h]
    congr 1
    rw [hhs]; field_simp
  rw [Finset.mul_sum, ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hpiece k

end analysis

/-- **Eq. (A28)** (condition number of the history-state linear system; arXiv:2605.16195v1,
pp. 13-14, proof of Theorem 5). There is a universal constant `C₀` such that: for
`a ≥ ‖A‖`, `t > 0`, `M = ⌈ta⌉ > 1`, `R ≥ 1`, `h = t/M`, and a Taylor order `K` with
`‖V^m − e^{hmA}‖ ≤ 1/(M+R)` for `1 ≤ m ≤ M` (`V = ∑_{k≤K} (hA)^k/k!`, (A15), (A23) with
`ϵ_hist ≤ 1`), the matrix `𝒜` of (A14) is invertible and
`κ_𝒜 = ‖𝒜‖ ‖𝒜⁻¹‖ ≤ C₀ (a ∫₀ᵗ ds ‖e^{sA}‖ + R max_{s∈[0,t]} ‖e^{sA}‖)`, for arbitrary `A`
(no sign condition on the log-norm). -/
theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (a t : ℝ) (R K : ℕ),
        0 < a → specNorm A ≤ a → 0 < t → 1 < ⌈t * a⌉₊ → 1 ≤ R →
        (∀ m : ℕ, 1 ≤ m → m ≤ ⌈t * a⌉₊ →
          specNorm (taylorV A (t / ⌈t * a⌉₊) K ^ m - expT (t / ⌈t * a⌉₊ * m) A) ≤
            1 / ((⌈t * a⌉₊ : ℝ) + R)) →
        IsUnit (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R) ∧
          specNorm (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R) *
              specNorm (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R)⁻¹ ≤
            C₀ * (a * intExpNorm A t + R * maxExpNorm A t) := by
  refine ⟨30, by norm_num, ?_⟩
  intro ι _ _ A a t R K ha hA ht hM1 hR hV
  set M := ⌈t * a⌉₊ with hMdef
  set h := t / M with hh
  set V := taylorV A h K with hVdef
  have hsys : sysMat A h K M R = Sys V M R := rfl
  have hinv := Sys_mul_Xinv V M R
  have hinv' : Xinv V M R * Sys V M R = 1 := mul_eq_one_comm.1 hinv
  refine ⟨?_, ?_⟩
  · rw [hsys]; exact ⟨⟨Sys V M R, Xinv V M R, hinv, hinv'⟩, rfl⟩
  rw [hsys, Matrix.inv_eq_right_inv hinv]
  show ‖Sys V M R‖ * ‖Xinv V M R‖ ≤ 30 * (a * intExpNorm A t + R * maxExpNorm A t)
  -- basic facts
  have hA' : ‖A‖ ≤ a := hA
  have hM1' : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hta : 1 < t * a := by have := Nat.lt_ceil.1 hM1; exact_mod_cast this
  have hMlt : (M : ℝ) < t * a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMa : t * a ≤ M := Nat.le_ceil _
  have hMt : (M : ℝ) / t ≤ 2 * a := by
    rw [div_le_iff₀ ht]; linarith
  have hhpos : 0 < h := div_pos ht hM0
  have hha : h * ‖A‖ ≤ 1 := by
    calc h * ‖A‖ ≤ h * a := mul_le_mul_of_nonneg_left hA' hhpos.le
      _ ≤ 1 := by rw [hh, div_mul_eq_mul_div, div_le_one hM0]; exact hMa
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hMR : (0 : ℝ) < (M : ℝ) + R := by positivity
  have hinvMR : 1 / ((M : ℝ) + R) ≤ 1 := by
    rw [div_le_one hMR]; linarith
  -- the maximum of `‖e^{sA}‖`
  have hcont : ContinuousOn (fun s => specNorm (expT s A)) (Icc 0 t) :=
    (continuous_norm.comp (expT_cont' A)).continuousOn
  have hbdd : BddAbove ((fun s => specNorm (expT s A)) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hmaxE : ∀ s ∈ Icc 0 t, ‖expT s A‖ ≤ maxExpNorm A t := fun s hs =>
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hmax0 : 0 ≤ maxExpNorm A t := le_trans (norm_nonneg _) (hmaxE 0 ⟨le_rfl, ht.le⟩)
  set I := ∫ s in (0 : ℝ)..t, ‖expT s A‖ with hI
  have hIeq : intExpNorm A t = I := rfl
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.le (fun s _ => norm_nonneg _)
  -- powers of `V`
  have hVk : ∀ k : ℕ, 1 ≤ k → k ≤ M → ‖V ^ k‖ ≤ ‖expT (h * k) A‖ + 1 / ((M : ℝ) + R) := by
    intro k hk1 hk2
    have := hV k hk1 hk2
    have h2 : ‖V ^ k‖ ≤ ‖V ^ k - expT (h * k) A‖ + ‖expT (h * k) A‖ := by
      have := norm_sub_norm_le (V ^ k) (expT (h * k) A); linarith
    have h3 : ‖V ^ k - expT (h * k) A‖ ≤ 1 / ((M : ℝ) + R) := this
    linarith
  have hhk : ∀ k : ℕ, k ≤ M → h * k ∈ Icc 0 t := by
    intro k hk
    constructor
    · positivity
    · have : (k : ℝ) ≤ M := by exact_mod_cast hk
      calc h * k ≤ h * M := mul_le_mul_of_nonneg_left this hhpos.le
        _ = t := by rw [hh]; field_simp
  have hB : ∀ k ≤ M, ‖V ^ k‖ ≤ maxExpNorm A t + 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [pow_zero]; have := norm_one_le (ι := Fin (M + R) × ι)
      have := norm_one_le (ι := ι); linarith
    · have := hVk k hpos hk
      have := hmaxE _ (hhk k hk)
      linarith
  have hS : ∑ k ∈ Finset.range (M + 1), ‖V ^ k‖ ≤ 2 + Real.exp 1 * ((M : ℝ) / t) * I := by
    rw [Finset.sum_range_succ', pow_zero]
    have hsum := sum_exp_le A a t ha hA' ht M hM1' hMa
    have h1 : ∑ k ∈ Finset.range M, ‖V ^ (k + 1)‖ ≤
        ∑ k ∈ Finset.range M, (‖expT (t / M * ((k : ℝ) + 1)) A‖ + 1 / ((M : ℝ) + R)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_range] at hk
      have := hVk (k + 1) (by omega) (by omega)
      push_cast at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (M : ℝ) * (1 / ((M : ℝ) + R)) ≤ 1 := by
      rw [mul_one_div, div_le_one hMR]; linarith
    have h3 : ∑ k ∈ Finset.range M, ‖expT (t / M * ((k : ℝ) + 1)) A‖ ≤
        Real.exp 1 * ((M : ℝ) / t) * I := by
      have := hsum
      rw [← hI] at this
      have ht' : 0 < t / M := div_pos ht hM0
      have e : Real.exp 1 * ((M : ℝ) / t) * I = (Real.exp 1 * I) / (t / M) := by
        field_simp
      rw [e, le_div_iff₀ ht', mul_comm]
      exact this
    have h0 := norm_one_le (ι := ι)
    linarith
  -- the norm of the system matrix
  have hV1 : ‖V‖ ≤ Real.exp 1 + 1 := by
    have h1 := hVk 1 le_rfl hM1'
    rw [pow_one] at h1
    simp only [Nat.cast_one, mul_one] at h1
    have h2 : ‖expT h A‖ ≤ Real.exp 1 := by
      refine (norm_expT_le _ _).trans (Real.exp_le_exp.2 ?_)
      rw [abs_of_pos hhpos]
      exact hha
    linarith
  have he := Real.exp_one_lt_d9
  have hSys : ‖Sys V M R‖ ≤ 5 := by
    have := Sys_norm V M R (Real.exp 1 + 1) hV1 (by linarith [Real.exp_pos 1])
    linarith
  have hX : ‖Xinv V M R‖ ≤ (2 + Real.exp 1 * ((M : ℝ) / t) * I) + R * (maxExpNorm A t + 1) :=
    Xinv_norm V M R hR _ _ hB (by linarith) hS
  rw [hIeq]
  by_cases hne : Nonempty ι
  · have hmax1 : 1 ≤ maxExpNorm A t := by
      have := hmaxE 0 ⟨le_rfl, ht.le⟩
      have h1 : expT 0 A = 1 := by simp [expT, mexp]
      rw [h1, norm_one] at this
      exact this
    have hX' : ‖Xinv V M R‖ ≤ 2 * Real.exp 1 * a * I + 4 * R * maxExpNorm A t := by
      have h1 : Real.exp 1 * ((M : ℝ) / t) * I ≤ Real.exp 1 * (2 * a) * I := by
        apply mul_le_mul_of_nonneg_right _ hI0
        exact mul_le_mul_of_nonneg_left hMt (Real.exp_pos 1).le
      have h2 : 2 + (R : ℝ) * (maxExpNorm A t + 1) ≤ 4 * R * maxExpNorm A t := by
        nlinarith
      linarith
    have hX0 : 0 ≤ ‖Xinv V M R‖ := norm_nonneg _
    calc ‖Sys V M R‖ * ‖Xinv V M R‖ ≤ 5 * (2 * Real.exp 1 * a * I + 4 * R * maxExpNorm A t) :=
          mul_le_mul hSys hX' hX0 (by norm_num)
      _ ≤ 30 * (a * I + R * maxExpNorm A t) := by
          have : 0 ≤ a * I := mul_nonneg ha.le hI0
          have : 0 ≤ (R : ℝ) * maxExpNorm A t := mul_nonneg (by linarith) hmax0
          nlinarith
  · have hempty : IsEmpty ι := not_nonempty_iff.1 hne
    have h0 : Sys V M R = 0 := by
      ext p q
      exact (hempty.false p.2).elim
    rw [h0, norm_zero, zero_mul]
    have : 0 ≤ a * I := mul_nonneg ha.le hI0
    have : 0 ≤ (R : ℝ) * maxExpNorm A t := mul_nonneg (by linarith) hmax0
    linarith
