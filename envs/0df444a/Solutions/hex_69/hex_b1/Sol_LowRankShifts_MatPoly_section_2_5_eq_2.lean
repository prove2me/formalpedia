-- Prove2me | solution 1 for LowRankShifts.MatPoly.section_2_5_eq_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:07:54.0755+00:00
-- url     : https://prove2.me/submissions/9e040d66-27e1-45a4-9783-6baaa847a44e

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_74.hex_b7.Def_LowRankShifts_MatPoly_Fourier

set_option autoImplicit false

namespace LRS
open LowRankShifts.MatPoly ZamirInversion581.Mult

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin m) (ZMod p)

lemma omega_eq (z : ZMod p) : omegaInvPow z = ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ZMod.toCircle_apply, omegaInvPow,
    Complex.exp_neg]

lemma omega_zero : omegaInvPow (0 : ZMod p) = 1 := by
  rw [omega_eq, neg_zero, AddChar.map_zero_eq_one]

lemma omega_add (a b : ZMod p) : omegaInvPow (a + b) = omegaInvPow a * omegaInvPow b := by
  rw [omega_eq, omega_eq, omega_eq, neg_add, AddChar.map_add_eq_mul]

lemma omega_conj (a : ZMod p) : (starRingEnd ℂ) (omegaInvPow a) = omegaInvPow (-a) := by
  rw [omega_eq, omega_eq, neg_neg, AddChar.map_neg_eq_conj, Complex.conj_conj]

lemma omega_norm (a : ZMod p) : ‖omegaInvPow a‖ = 1 := by
  rw [omega_eq]
  exact AddChar.norm_apply _ _

lemma frob_add (W X Y : Mat) : frob W (X + Y) = frob W X + frob W Y := by
  simp [frob, mul_add, Finset.sum_add_distrib]

lemma frob_neg (W X : Mat) : frob W (-X) = -frob W X := by
  simp [frob]

lemma frob_comm (W X : Mat) : frob W X = frob X W := by
  simp [frob, mul_comm]

lemma frob_zero_left (X : Mat) : frob (0 : Mat) X = 0 := by
  simp [frob]

/-- the character `X ↦ ω^{-⟨W,X⟩}` -/
noncomputable def psi (W : Mat) : AddChar Mat ℂ where
  toFun X := omegaInvPow (frob W X)
  map_zero_eq_one' := by
    show omegaInvPow (frob W 0) = 1
    rw [frob_comm, frob_zero_left, omega_zero]
  map_add_eq_mul' X Y := by
    show omegaInvPow (frob W (X + Y)) = _
    rw [frob_add, omega_add]

lemma psi_apply (W X : Mat) : psi W X = omegaInvPow (frob W X) := rfl

lemma psi_ne_one (W : Mat) (hW : W ≠ 0) : psi W ≠ 1 := by
  intro h
  apply hW
  ext i j
  have h1 := DFunLike.congr_fun h (Matrix.of fun a b => if a = i ∧ b = j then (1 : ZMod p) else 0)
  rw [psi_apply, AddChar.one_apply, omega_eq] at h1
  have h2 : frob W (Matrix.of fun a b => if a = i ∧ b = j then (1 : ZMod p) else 0) = W i j := by
    simp only [frob, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  rw [h2] at h1
  have h3 : ZMod.stdAddChar (-(W i j)) = (ZMod.stdAddChar (0 : ZMod p) : ℂ) := by
    rw [h1, AddChar.map_zero_eq_one]
  have h4 := ZMod.injective_stdAddChar h3
  simpa using h4

lemma orth (W : Mat) :
    ∑ X : Mat, omegaInvPow (frob W X) = if W = 0 then (Fintype.card Mat : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [frob_zero_left, omega_zero]
  · exact AddChar.sum_eq_zero_of_ne_one (psi_ne_one W h)

lemma fourier_zero (f : Mat → ℂ) : LowRankShifts.MatPoly.fourier f 0 = ∑ X, f X := by
  simp [LowRankShifts.MatPoly.fourier, frob_zero_left, omega_zero]

lemma parseval (q : Mat → ℝ) :
    ∑ W : Mat, ‖LowRankShifts.MatPoly.fourier (fun X => (q X : ℂ)) W‖ ^ 2 = (Fintype.card Mat : ℝ) * ∑ X, q X ^ 2 := by
  have h : ((∑ W : Mat, ‖LowRankShifts.MatPoly.fourier (fun X => (q X : ℂ)) W‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card Mat : ℝ) * ∑ X, q X ^ 2 : ℝ) : ℂ) := by
    push_cast
    have e1 : ∀ W : Mat, ((‖LowRankShifts.MatPoly.fourier (fun X => (q X : ℂ)) W‖ : ℂ)) ^ 2 =
        ∑ X : Mat, ∑ Y : Mat, (q X : ℂ) * (q Y : ℂ) * omegaInvPow (frob (X - Y) W) := by
      intro W
      rw [← Complex.mul_conj']
      unfold LowRankShifts.MatPoly.fourier
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
      rw [map_mul, Complex.conj_ofReal, omega_conj, frob_comm (X - Y) W, sub_eq_add_neg,
        frob_add, frob_neg, omega_add]
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [fun X => Finset.sum_comm (s := (Finset.univ : Finset Mat))
      (t := (Finset.univ : Finset Mat))
      (f := fun W Y => (q X : ℂ) * (q Y : ℂ) * omegaInvPow (frob (X - Y) W)), ← Finset.mul_sum,
      orth, sub_eq_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_eq_single X]
    · rw [if_pos rfl]; ring
    · intro Y _ hY
      rw [if_neg (Ne.symm hY), mul_zero]
    · simp
  exact_mod_cast h

lemma card_mat : (Fintype.card Mat : ℝ) = (p : ℝ) ^ (n * m) := by
  have h : Fintype.card Mat = p ^ (n * m) := by
    rw [← Nat.card_eq_fintype_card]
    show Nat.card (Fin n → Fin m → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [h]
  push_cast
  rfl

lemma var_formula {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g = (∑ x, g x ^ 2) / (Fintype.card α : ℝ) - ((∑ x, g x) / (Fintype.card α : ℝ)) ^ 2 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold unifVar unifMean
  have : ∀ x, (g x - (∑ x, g x) / (Fintype.card α : ℝ)) ^ 2 =
      g x ^ 2 - 2 * ((∑ x, g x) / (Fintype.card α : ℝ)) * g x +
        ((∑ x, g x) / (Fintype.card α : ℝ)) ^ 2 := fun x => by ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma var_fourier (q : Mat → ℝ) :
    unifVar q = ((p : ℝ) ^ (2 * n * m))⁻¹ *
        ∑ W ∈ Finset.univ.filter (fun W : Mat => W ≠ 0),
          ‖LowRankShifts.MatPoly.fourier (fun X => (q X : ℂ)) W‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) < (p : ℝ) ^ (n * m) := pow_pos hp _
  have h1 := parseval q
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Mat => W ≠ 0)] at h1
  have h2 : ∑ W ∈ Finset.univ.filter (fun W : Mat => ¬ W ≠ 0),
      ‖LowRankShifts.MatPoly.fourier (fun X => (q X : ℂ)) W‖ ^ 2 = (∑ X, q X) ^ 2 := by
    have : Finset.univ.filter (fun W : Mat => ¬ W ≠ 0) = {0} := by
      ext W; simp
    rw [this, Finset.sum_singleton, fourier_zero, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [h2, card_mat] at h1
  rw [var_formula, card_mat]
  have e : (p : ℝ) ^ (2 * n * m) = ((p : ℝ) ^ (n * m)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  rw [e, eq_sub_of_add_eq h1]
  field_simp

end LRS
open LowRankShifts.MatPoly in
theorem solution {p : ℕ} [Fact p.Prime] {n m : ℕ}
    (q : Matrix (Fin n) (Fin m) (ZMod p) → ℝ) :
    ZamirInversion581.Mult.unifVar q =
      ((p : ℝ) ^ (2 * n * m))⁻¹ *
        ∑ W ∈ Finset.univ.filter (fun W : Matrix (Fin n) (Fin m) (ZMod p) => W ≠ 0),
          ‖fourier (fun X => (q X : ℂ)) W‖ ^ 2 := LRS.var_fourier q
