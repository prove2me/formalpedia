-- Prove2me | solution 1 for HKOT23.FiniteSampler.exact_rational_product
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:50.386437+00:00
-- url     : https://prove2.me/submissions/8d51e786-1977-4386-b644-2a48575fb85f

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem solution (d : ℕ) (g : List (Section5IntegerMatrix d)) :
    (g.map (fun N => (5:ℂ)⁻¹ • N.toRational.toComplex)).reverse.prod =
      ((5:ℂ)^g.length)⁻¹ •
        (g.foldl (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by
  let f (N : Section5IntegerMatrix d) := N.toRational.toComplex
  have H (A B : Section5IntegerMatrix d) : f (A.mul B) = f A * f B := by
    ext i j
    simp only [f,Section5IntegerMatrix.mul,Section5IntegerMatrix.toRational,
      Section5RationalMatrix.toComplex,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.mul_apply,Rat.cast_intCast,Int.cast_add,Int.cast_sub,Int.cast_sum,Int.cast_mul]
    push_cast
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination -(A.im i k:ℂ)*(B.im k j:ℂ)*Complex.I_mul_I
  have H₁ : f (Section5IntegerMatrix.one d) = 1 := by
    ext i j
    simp [f,Section5IntegerMatrix.one,Section5IntegerMatrix.toRational,
      Section5RationalMatrix.toComplex,Matrix.one_apply]
    split_ifs <;> norm_num
  have fold (l : List (Section5IntegerMatrix d)) (A : Section5IntegerMatrix d) :
      f (l.foldl (fun A B => B.mul A) A) = (l.map f).reverse.prod * f A := by
    induction l generalizing A with
    | nil => simp
    | cons B l ih =>
      rw [List.foldl_cons,ih,H]
      simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  have scale (l : List (Section5IntegerMatrix d)) :
      (l.map (fun N => (5:ℂ)⁻¹ • f N)).reverse.prod =
        ((5:ℂ)^l.length)⁻¹ • (l.map f).reverse.prod := by
    induction l with
    | nil => simp
    | cons A l ih =>
      simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one,List.length_cons]
      rw [ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,mul_inv]
  change (g.map (fun N => (5:ℂ)⁻¹ • f N)).reverse.prod =
    ((5:ℂ)^g.length)⁻¹ • f (g.foldl (fun A B => B.mul A) (Section5IntegerMatrix.one d))
  rw [scale,fold,H₁,mul_one]
