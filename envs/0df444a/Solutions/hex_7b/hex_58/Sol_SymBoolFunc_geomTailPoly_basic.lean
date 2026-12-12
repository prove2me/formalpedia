-- Prove2me | solution 1 for SymBoolFunc.geomTailPoly_basic
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:56.275868+00:00
-- url     : https://prove2.me/submissions/9ac4d5cb-9c45-44f6-94a8-90fb3d9c2a0d

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem eval_descPochhammer_comp_sub_one (a : ℕ) (w : ℂ) :
    ((descPochhammer ℂ a).comp (X - 1)).eval w = (descPochhammer ℂ a).eval (w - 1) := by
  rw [eval_comp]; simp

theorem geomTailPoly_eval (m : ℕ) (q : ℝ) (w : ℂ) :
    (geomTailPoly m q).eval w = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a /
        (a.factorial : ℂ) * (descPochhammer ℂ a).eval (w - 1) := by
  simp only [geomTailPoly, eval_finsetSum, eval_mul, eval_C, eval_descPochhammer_comp_sub_one]

theorem prod_neg_one_sub (a : ℕ) : ∏ k ∈ range a, ((-1 : ℂ) - k) = (-1) ^ a * a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- `ψ_{m,q}` has degree `m` and `ψ_{m,q}(0) = 1`. -/
theorem geomTailPoly_basic__sol (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (geomTailPoly m q).natDegree = m ∧ (geomTailPoly m q).eval 0 = 1 := by
  have hg : (1 - (q : ℂ)) ≠ 0 := by
    intro h
    have : (1 - q : ℝ) = 0 := by exact_mod_cast h
    linarith
  set c : ℕ → ℂ := fun a ↦ (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) *
    (1 - (q : ℂ)) ^ a / (a.factorial : ℂ) with hc
  have hX1 : (X - 1 : ℂ[X]) = X - C 1 := by rw [C_1]
  have hterm : ∀ a, (C (c a) * (descPochhammer ℂ a).comp (X - 1)).natDegree ≤ a := fun a ↦ by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, descPochhammer_natDegree, hX1, natDegree_X_sub_C, mul_one]
  have hmon : ∀ a, ((descPochhammer ℂ a).comp (X - 1)).Monic := fun a ↦ by
    rw [hX1]
    exact (monic_descPochhammer ℂ a).comp (monic_X_sub_C 1) (by rw [natDegree_X_sub_C]; norm_num)
  have hdeg : ∀ a, ((descPochhammer ℂ a).comp (X - 1)).natDegree = a := fun a ↦ by
    rw [natDegree_comp, descPochhammer_natDegree, hX1, natDegree_X_sub_C, mul_one]
  constructor
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun a ha ↦
        (hterm a).trans (Nat.lt_succ_iff.mp (mem_range.mp ha))
    · rw [geomTailPoly, finsetSum_coeff, sum_range_succ]
      have hzero : ∑ a ∈ range m, (C (c a) * (descPochhammer ℂ a).comp (X - 1)).coeff m = 0 :=
        sum_eq_zero fun a ha ↦ coeff_eq_zero_of_natDegree_lt
          ((hterm a).trans_lt (mem_range.mp ha))
      rw [hzero, zero_add, coeff_C_mul]
      have hlc : ((descPochhammer ℂ m).comp (X - 1)).coeff m = 1 := by
        have := (hmon m).leadingCoeff
        rwa [leadingCoeff, hdeg] at this
      rw [hlc, mul_one]
      refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast (Nat.choose_pos le_rfl).ne')) (pow_ne_zero _ ?_))
        (pow_ne_zero _ hg)) (by exact_mod_cast m.factorial_ne_zero)
      exact_mod_cast hq.ne'
  · rw [geomTailPoly_eval]
    have h : ∀ a ∈ range (m + 1), (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) *
        (1 - (q : ℂ)) ^ a / (a.factorial : ℂ) * (descPochhammer ℂ a).eval (0 - 1) =
        (1 - (q : ℂ)) ^ a * (q : ℂ) ^ (m - a) * (m.choose a : ℂ) := by
      intro a _
      rw [zero_sub, descPochhammer_eval_eq_prod_range, prod_neg_one_sub]
      have : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
      field_simp
      ring_nf
      rw [mul_comm a 2, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [sum_congr rfl h, ← add_pow]
    simp

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.geomTailPoly_basic__sol := @SymBoolFunc.geomTailPoly_basic__sol
