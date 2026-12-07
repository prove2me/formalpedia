-- Prove2me | solution 1 for HaahQSP.Decomp.theorem_2_product_mem
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:27:34.192962+00:00
-- url     : https://prove2.me/submissions/4f3a7713-8d80-47dd-809a-6bf264d99cec

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Int.Interval
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting

namespace HaahQSPThm2

open HaahQSP.Decomp
open scoped Matrix

noncomputable def step (C : ℤ → Mat2) (P : Mat2) (k : ℤ) : Mat2 :=
  C (k - 1) * P + C (k + 1) * (1 - P)

lemma sum_shift (f : ℤ → Mat2) (a b c : ℤ) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ j ∈ Finset.Icc (a - c) (b - c), f (j + c) := by
  apply Finset.sum_nbij' (· - c) (· + c) <;> intro x hx <;>
    simp_all [Finset.mem_Icc]; omega

lemma sum_widen (n : ℕ) (C : ℤ → Mat2) (hC : ∀ j : ℤ, (n : ℤ) < |j| → C j = 0)
    (g : ℤ → Mat2 → Mat2) (hg : ∀ j, g j 0 = 0) (a b : ℤ) (ha : a ≤ -(n : ℤ))
    (hb : (n : ℤ) ≤ b) :
    ∑ j ∈ Finset.Icc a b, g j (C j) = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, g j (C j) := by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx hx'
    rw [hC x (by rcases hx' with h | h <;> [exact lt_abs.2 (Or.inr (by omega));
      exact lt_abs.2 (Or.inl h)]), hg]

lemma eval_step (n : ℕ) (C : ℤ → Mat2) (hC : ∀ j : ℤ, (n : ℤ) < |j| → C j = 0)
    (P : Mat2) (t : ℂ) (ht : t ≠ 0) :
    eval (n + 1) (step C P) t = eval n C t * prim P t := by
  unfold eval step prim
  simp only [smul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_add, Matrix.mul_smul,
    smul_mul_assoc]
  congr 1
  · rw [sum_shift _ _ _ 1]
    simp only [add_sub_cancel_right]
    rw [sum_widen n C hC (fun j M => t ^ (j + 1) • (M * P)) (by simp) (-((n + 1 : ℕ) : ℤ) - 1)
      (((n + 1 : ℕ) : ℤ) - 1) (by push_cast; omega) (by push_cast; omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_sub_cancel_right, zpow_add₀ ht, zpow_one, smul_smul, mul_comm]
  · rw [sum_shift _ _ _ (-1)]
    simp only [neg_add_cancel_right]
    rw [sum_widen n C hC (fun j M => t ^ (j + -1) • (M * (1 - P))) (by simp)
      (-((n + 1 : ℕ) : ℤ) - -1) (((n + 1 : ℕ) : ℤ) - -1) (by push_cast; omega) (by push_cast; omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zpow_add₀ ht, zpow_neg, zpow_one, smul_smul, mul_comm]

lemma prim_mem (P : Mat2) (hP : IsRankOneProj P) (η : ℂ) (hη : ‖η‖ = 1) :
    prim P η ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨hH, hPP, htr⟩ := hP
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have hconj : (starRingEnd ℂ) η = η⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hη]; simp
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · have hs : star (prim P η) = η⁻¹ • P + η • (1 - P) := by
      unfold prim
      rw [star_add, star_smul, star_smul, star_sub, star_one]
      change (starRingEnd ℂ) η • Pᴴ + (starRingEnd ℂ) η⁻¹ • (1 - Pᴴ) = _
      rw [hH.eq, map_inv₀, hconj, inv_inv]
    rw [hs]; unfold prim
    have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
    have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    have h3 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, h1, sub_zero]
    simp only [add_mul, mul_add, smul_mul_smul, h1, h2, h3, hPP, smul_zero, add_zero, zero_add,
      mul_inv_cancel₀ hη0, inv_mul_cancel₀ hη0, one_smul]
    abel
  · have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
      have := congrFun (congrFun hPP 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      simp [Matrix.trace, Fin.sum_univ_two] at htr
      linear_combination P 0 0 * htr - this
    have hd' : P 1 1 = 1 - P 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two] at htr; linear_combination htr
    rw [hd'] at hd
    have huv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0
    rw [Matrix.det_fin_two]
    simp only [prim, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, hd']
    simp
    linear_combination (η - η⁻¹) ^ 2 * hd + huv

end HaahQSPThm2

open HaahQSP.Decomp HaahQSPThm2 in
theorem solution (n : ℕ) (Ps : Fin n → Mat2)
    (hPs : ∀ j, IsRankOneProj (Ps j)) :
    ∃ C : ℤ → Mat2, ESet n C ∧
      ∀ t : ℂ, t ≠ 0 → eval n C t = prodPrim n Ps t := by
  induction n with
  | zero =>
    refine ⟨fun k => if k = 0 then 1 else 0, ⟨⟨fun j hj => ?_, fun η _ => ?_⟩, fun k hk => ?_⟩,
      fun t _ => ?_⟩
    · have : j ≠ 0 := by rintro rfl; simp at hj
      simp [this]
    · simp [eval]
    · have : k ≠ 0 := by rintro rfl; simp at hk
      simp [this]
    · simp [eval, prodPrim]
  | succ n ih =>
    obtain ⟨C, ⟨⟨hsupp, hsu⟩, hpar⟩, hev⟩ := ih (fun i => Ps i.castSucc) (fun i => hPs _)
    have hprod : ∀ t, prodPrim (n + 1) Ps t =
        prodPrim n (fun i => Ps i.castSucc) t * prim (Ps (Fin.last n)) t := by
      intro t; simp only [prodPrim]; rw [List.ofFn_succ', List.prod_concat]
    refine ⟨step C (Ps (Fin.last n)), ⟨⟨fun j hj => ?_, fun η hη => ?_⟩, fun k hk => ?_⟩,
      fun t ht => ?_⟩
    · push_cast at hj
      rcases lt_abs.1 hj with h | h
      · simp [step, hsupp (j - 1) (lt_abs.2 (Or.inl (by omega))),
          hsupp (j + 1) (lt_abs.2 (Or.inl (by omega)))]
      · simp [step, hsupp (j - 1) (lt_abs.2 (Or.inr (by omega))),
          hsupp (j + 1) (lt_abs.2 (Or.inr (by omega)))]
    · have hη0 : η ≠ 0 := by rintro rfl; simp at hη
      rw [eval_step n C hsupp _ η hη0]
      exact mul_mem (hsu η hη) (prim_mem _ (hPs _) η hη)
    · have e1 := hpar (k - 2) (by obtain ⟨m, rfl⟩ := hk; exact ⟨m - 1, by ring⟩)
      have e2 := hpar k hk
      unfold step; push_cast
      rw [show -((n : ℤ) + 1) + k - 1 = -(n : ℤ) + (k - 2) by ring,
        show -((n : ℤ) + 1) + k + 1 = -(n : ℤ) + k by ring, e1, e2]
      simp
    · rw [eval_step n C hsupp _ t ht, hev t ht, hprod]
