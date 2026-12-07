-- Prove2me | solution 1 for HaahQSP.Decomp.leading_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:37:09.402088+00:00
-- url     : https://prove2.me/submissions/4d3155a4-fb6d-455d-aafd-d9c89a33f504

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting

open scoped Matrix
open Polynomial HaahQSP.Decomp

namespace HaahQSPLeadNe

lemma circle_infinite : {η : ℂ | ‖η‖ = 1}.Infinite := by
  have hinj : Set.InjOn (fun θ : ℝ => ((Circle.exp θ : Circle) : ℂ)) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    refine Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi]) hx hy ?_
    exact Subtype.ext hxy
  refine Set.Infinite.mono ?_ ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj)
  rintro _ ⟨θ, -, rfl⟩
  simp

lemma coeff_lemma (n : ℕ) (a b : ℤ → ℂ)
    (h : ∀ t : ℂ, ‖t‖ = 1 → ∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ (-j) * a j =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ j * b j) :
    a (-n) = b n := by
  set I := Finset.Icc (-(n : ℤ)) n
  set P : ℂ[X] := ∑ j ∈ I, monomial ((n - j).toNat) (a j)
  set Q : ℂ[X] := ∑ j ∈ I, monomial ((j + n).toNat) (b j)
  have hev : ∀ t ∈ {η : ℂ | ‖η‖ = 1}, P.eval t = Q.eval t := by
    intro t ht
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have := congrArg (fun z : ℂ => t ^ n * z) (h t ht)
    simp only [Finset.mul_sum] at this
    simp only [P, Q, eval_finsetSum, eval_monomial]
    convert this using 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [I, Finset.mem_Icc] at hj
      have hnn : 0 ≤ (n : ℤ) - j := by omega
      rw [← zpow_natCast t ((n:ℤ) - j).toNat, Int.toNat_of_nonneg hnn, sub_eq_add_neg,
        zpow_add₀ ht0, zpow_natCast]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [I, Finset.mem_Icc] at hj
      have hnn : 0 ≤ j + (n : ℤ) := by omega
      rw [← zpow_natCast t (j + (n:ℤ)).toNat, Int.toNat_of_nonneg hnn,
        zpow_add₀ ht0, zpow_natCast]; ring
  have hPQ : P = Q := eq_of_infinite_eval_eq _ _ (circle_infinite.mono fun t ht => hev t ht)
  have hc := congrArg (fun p : ℂ[X] => p.coeff (2 * n)) hPQ
  simp only [P, Q, finsetSum_coeff, coeff_monomial] at hc
  have hmem1 : (-(n:ℤ)) ∈ I := by simp [I]
  have hmem2 : (n:ℤ) ∈ I := by simp [I]
  rw [Finset.sum_eq_single (-(n:ℤ)), Finset.sum_eq_single (n:ℤ)] at hc
  · rwa [if_pos (by omega), if_pos (by omega)] at hc
  · intro j hj hjn
    simp only [I, Finset.mem_Icc] at hj
    rw [if_neg]; omega
  · intro h; exact absurd hmem2 h
  · intro j hj hjn
    simp only [I, Finset.mem_Icc] at hj
    rw [if_neg]; omega
  · intro h; exact absurd hmem1 h

/-- `Uᴴ = adjugate U` for `U ∈ SU(2)`. -/
lemma star_eq_adj (U : Mat2) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Uᴴ = U.adjugate := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  obtain ⟨hu, hd⟩ := hU
  have h1 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hu
  have h2 : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  calc Uᴴ = star U * (U * U.adjugate) := by rw [h2, mul_one]; rfl
    _ = U.adjugate := by rw [← mul_assoc, h1, one_mul]

lemma entry_star (n : ℕ) (C : ℤ → Mat2) (t : ℂ) (ht : ‖t‖ = 1) (p q : Fin 2) :
    star (eval n C t p q) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ (-j) * star (C j p q) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hs : star t = t⁻¹ := (Complex.inv_eq_conj ht).symm
  simp only [HaahQSP.Decomp.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', star_zpow₀, hs, inv_zpow', mul_comm]

end HaahQSPLeadNe

open HaahQSPLeadNe in
theorem solution (n : ℕ) (C : ℤ → HaahQSP.Decomp.Mat2)
    (hC : HaahQSP.Decomp.ESet n C) (hdeg : HaahQSP.Decomp.HasDegree n C) :
    C (n : ℤ) ≠ 0 ↔ C (-(n : ℤ)) ≠ 0 := by
  have hU : ∀ t : ℂ, ‖t‖ = 1 → (eval n C t)ᴴ = (eval n C t).adjugate :=
    fun t ht => star_eq_adj _ (hC.1.2 t ht)
  have key : ∀ (p q : Fin 2) (g : ℤ → ℂ),
      (∀ t : ℂ, ‖t‖ = 1 → star (eval n C t q p) =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ j * g j) →
      star (C (-(n:ℤ)) q p) = g n := by
    intro p q g hg
    exact coeff_lemma n (fun j => star (C j q p)) g fun t ht => by
      rw [← entry_star n C t ht]; exact hg t ht
  have ent : ∀ (p q : Fin 2) (g : ℤ → ℂ),
      (∀ t : ℂ, ‖t‖ = 1 → (eval n C t).adjugate p q =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) n, t ^ j * g j) →
      star (C (-(n:ℤ)) q p) = g n := by
    intro p q g hg
    refine key p q g fun t ht => ?_
    rw [← hg t ht, ← hU t ht, Matrix.conjTranspose_apply]
  have e00 := ent 0 0 (fun j => C j 1 1) fun t ht => by
    simp [Matrix.adjugate_fin_two, HaahQSP.Decomp.eval, Matrix.sum_apply]
  have e11 := ent 1 1 (fun j => C j 0 0) fun t ht => by
    simp [Matrix.adjugate_fin_two, HaahQSP.Decomp.eval, Matrix.sum_apply]
  have e01 := ent 0 1 (fun j => -C j 0 1) fun t ht => by
    simp [Matrix.adjugate_fin_two, HaahQSP.Decomp.eval, Matrix.sum_apply]
  have e10 := ent 1 0 (fun j => -C j 1 0) fun t ht => by
    simp [Matrix.adjugate_fin_two, HaahQSP.Decomp.eval, Matrix.sum_apply]
  constructor
  · intro h h0
    apply h
    rw [h0] at e00 e11 e01 e10
    simp only [Matrix.zero_apply, star_zero, zero_eq_neg] at e00 e11 e01 e10
    ext i k
    fin_cases i <;> fin_cases k <;> simp only [Matrix.zero_apply] <;>
      first | exact e00.symm | exact e11.symm | exact e01 | exact e10
  · intro h h0
    apply h
    rw [h0] at e00 e11 e01 e10
    simp only [Matrix.zero_apply, neg_zero, star_eq_zero] at e00 e11 e01 e10
    ext i k
    fin_cases i <;> fin_cases k <;> simp only [Matrix.zero_apply] <;> assumption
