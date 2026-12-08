-- Prove2me | solution 1 for Helfgott.sum_char_mul_S_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T06:29:28.199159+00:00
-- url     : https://prove2.me/submissions/0026a6f0-9311-46b2-8a3a-223cab394042

import Mathlib
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

noncomputable def eR (t : ℝ) : ℂ := fourier 1 ((t : ℝ) : AddCircle (1 : ℝ))

lemma eR_apply (β : ℝ) : eR β = Complex.exp (2 * Real.pi * Complex.I * β) := by
  unfold eR
  rw [fourier_apply, one_zsmul, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

lemma fourier_addR (n : ℤ) {x y : ℝ} :
    fourier n (((x + y : ℝ) : AddCircle (1 : ℝ)))
      = fourier n ((x : ℝ) : AddCircle (1 : ℝ)) * fourier n ((y : ℝ) : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add]
  simp

lemma fourier_real_mul (n : ℤ) (β : ℝ) :
    fourier n ((β : ℝ) : AddCircle (1 : ℝ)) = eR ((n : ℝ) * β) := by
  unfold eR
  rw [fourier_apply, fourier_apply, one_zsmul]
  rw [show (n • (↑β : AddCircle (1 : ℝ))) = (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) from by
    rw [← AddCircle.coe_zsmul (x := β) (n := n), zsmul_eq_mul]]

lemma natCast_mul_val {q : ℕ} [NeZero q] (n : ℕ) (b : ZMod q) :
    (n : ZMod q) * b = ((n * b.val : ℕ) : ZMod q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  push_cast
  ring

lemma div_eq_mod_div (q N : ℕ) [NeZero q] : (N : ℝ) / q = ((N % q : ℕ) : ℝ) / q + ((N / q : ℕ) : ℝ) := by
  have h : (N : ℝ) = (q : ℝ) * ((N / q : ℕ) : ℝ) + ((N % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N q).symm
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp
  linarith

lemma fourier_natCast (n : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, fourier_add (m := (k : ℤ)) (n := 1), ih, pow_succ]

lemma br_one {q : ℕ} [NeZero q] (b : ZMod q) :
    fourier 1 (((b.val : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) = ZMod.stdAddChar b := by
  rw [fourier_one, AddCircle.toCircle_apply_mk, Circle.coe_exp, ZMod.stdAddChar_apply,
    ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

lemma br_mul {q : ℕ} [NeZero q] (n : ℕ) (b : ZMod q) :
    fourier (n : ℤ) (((b.val : ℝ) / q : ℝ) : AddCircle (1 : ℝ))
      = ZMod.stdAddChar ((n : ZMod q) * b) := by
  rw [fourier_natCast n, br_one b, ← AddChar.map_nsmul_eq_pow ZMod.stdAddChar n b,
    nsmul_eq_mul]

theorem sum_char_mul_S_test {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (∑ b : ZMod q, ψ b * expSum a (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)))
      = gaussSum ψ ZMod.stdAddChar * Schar ψ⁻¹ a β := by
  classical
  have hsum : ∀ b : ZMod q, Summable fun n : ℕ =>
      ψ b * (a n * fourier (n : ℤ) (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))) := by
    intro b
    have h1 : Summable fun n : ℕ =>
        a n * fourier (n : ℤ) (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)) := by
      refine Summable.of_norm_bounded ha (fun n => ?_)
      rw [norm_mul]
      have hf : ‖fourier (n : ℤ) (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))‖ = 1 := by
        rw [fourier_apply]
        exact Circle.norm_coe _
      rw [hf, mul_one]
    exact h1.mul_left (ψ b)
  have e1 : ∀ b : ZMod q, ψ b * expSum a (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))
      = ∑' n : ℕ, ψ b * (a n * fourier (n : ℤ) (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))) := by
    intro b
    rw [expSum, ← tsum_mul_left]
  rw [Finset.sum_congr rfl (fun b _ => e1 b),
    ← Summable.tsum_finsetSum (fun b _ => hsum b), Schar, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases han : a n = 0
  · simp [han]
  have hu : IsUnit (n : ZMod q) := (ZMod.unitOfCoprime n (hcop n han)).isUnit
  have hterm : ∀ b : ZMod q, ψ b * (a n * fourier (n : ℤ) (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)))
      = a n * fourier (n : ℤ) ((β : ℝ) : AddCircle (1 : ℝ))
        * (ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) := by
    intro b
    rw [fourier_addR (n := n) (x := (b.val : ℝ) / q) (y := β), br_mul]
    ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum]
  have hg : ∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b)
      = gaussSum ψ (ZMod.stdAddChar.mulShift (hu.unit : ZMod q)) := by
    rw [gaussSum, IsUnit.unit_spec]
    rfl
  rw [hg, gaussSum_mulShift_eq ψ ZMod.stdAddChar hu.unit, IsUnit.unit_spec,
    fourier_real_mul (n := n) (β := β), eR_apply]
  push_cast
  ring

end Helfgott

theorem solution {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (∑ b : ZMod q, ψ b * expSum a (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)))
      = gaussSum ψ ZMod.stdAddChar * Schar ψ⁻¹ a β :=
  Helfgott.sum_char_mul_S_test ψ ha hcop β
