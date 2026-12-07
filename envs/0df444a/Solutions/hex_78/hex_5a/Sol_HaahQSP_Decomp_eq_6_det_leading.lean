-- Prove2me | solution 1 for HaahQSP.Decomp.eq_6_det_leading
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:24:34.299081+00:00
-- url     : https://prove2.me/submissions/d3707be8-52cf-47f0-a7a2-ff04597608de

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting

open scoped Matrix
open Polynomial HaahQSP.Decomp

namespace HaahQSPEq6

lemma circle_infinite : {η : ℂ | ‖η‖ = 1}.Infinite := by
  have hinj : Set.InjOn (fun θ : ℝ => ((Circle.exp θ : Circle) : ℂ)) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    refine Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi]) hx hy ?_
    exact Subtype.ext hxy
  refine Set.Infinite.mono ?_ ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj)
  rintro _ ⟨θ, -, rfl⟩
  simp

/-- If `∑_{j,k} t^j t^k c j k = 1` on an infinite set of nonzero `t`, the extreme
coefficients `c n n` and `c (-n) (-n)` vanish. -/
lemma key (n : ℕ) (hn : 0 < n) (c : ℤ → ℤ → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h0 : ∀ t ∈ S, t ≠ 0)
    (h : ∀ t ∈ S, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      t ^ j * t ^ k * c j k = 1) :
    c n n = 0 ∧ c (-n) (-n) = 0 := by
  set I := Finset.Icc (-(n : ℤ)) n
  set P : ℂ[X] := ∑ j ∈ I, ∑ k ∈ I, monomial ((j + k + 2 * n).toNat) (c j k)
  have hev : ∀ t ∈ S, P.eval t = (monomial (2 * n) (1 : ℂ)).eval t := by
    intro t ht
    have ht0 := h0 t ht
    have := congrArg (fun z : ℂ => t ^ (2 * n) * z) (h t ht)
    simp only [Finset.mul_sum] at this
    rw [eval_monomial, mul_comm, ← this]
    simp only [P, eval_finsetSum, eval_monomial]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    simp only [I, Finset.mem_Icc] at hj hk
    have hnn : 0 ≤ j + k + 2 * n := by omega
    have : t ^ ((j + k + 2 * n).toNat) = t ^ (2 * n) * (t ^ j * t ^ k) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_add₀ ht0, zpow_add₀ ht0,
        ← zpow_natCast]
      push_cast; ring
    rw [this]; ring
  have hP : P = monomial (2 * n) (1 : ℂ) :=
    eq_of_infinite_eval_eq _ _ (hS.mono fun t ht => hev t ht)
  have coeff_at : ∀ (m : ℕ) (a : ℤ), a ∈ I → m ≠ 2 * n → (a + a + 2 * n).toNat = m →
      (∀ j ∈ I, ∀ k ∈ I, (j + k + 2 * n).toNat = m → j = a ∧ k = a) → c a a = 0 := by
    intro m a ha hm he huniq
    have hc := congrArg (fun p : ℂ[X] => p.coeff m) hP
    simp only [P, finsetSum_coeff, coeff_monomial] at hc
    rw [if_neg (by omega)] at hc
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a] at hc
    · rwa [if_pos he] at hc
    · intro k hk hka
      rw [if_neg]; intro he'; exact hka (huniq a ha k hk he').2
    · intro h; exact absurd ha h
    · intro j hj hja
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg]; intro he'; exact hja (huniq j hj k hk he').1
    · intro h; exact absurd ha h
  constructor
  · refine coeff_at (4 * n) n (by simp [I]) (by omega) (by omega) ?_
    intro j hj k hk he
    simp only [I, Finset.mem_Icc] at hj hk
    omega
  · refine coeff_at 0 (-n) (by simp [I]) (by omega) (by omega) ?_
    intro j hj k hk he
    simp only [I, Finset.mem_Icc] at hj hk
    omega

lemma det_eval (n : ℕ) (C : ℤ → Mat2) (t : ℂ) :
    Matrix.det (eval n C t) = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      t ^ j * t ^ k * (C j 0 0 * C k 1 1 - C j 0 1 * C k 1 0) := by
  rw [Matrix.det_fin_two]
  simp only [HaahQSP.Decomp.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_ <;> ring

end HaahQSPEq6

open HaahQSPEq6 in
theorem solution (n : ℕ) (hn : 0 < n) (C : ℤ → HaahQSP.Decomp.Mat2)
    (hC : HaahQSP.Decomp.PSet n C) :
    Matrix.det (C (n : ℤ)) = 0 ∧
    Matrix.det (C (-(n : ℤ))) = 0 := by
  have hS0 : ∀ t ∈ {η : ℂ | ‖η‖ = 1}, t ≠ 0 := by
    rintro t ht rfl; simp at ht
  have h := key n hn (fun j k => C j 0 0 * C k 1 1 - C j 0 1 * C k 1 0) _ circle_infinite hS0
    (fun η hη => by
      rw [← det_eval]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp (hC.2 η hη)).2)
  simp only [Matrix.det_fin_two]
  exact h
