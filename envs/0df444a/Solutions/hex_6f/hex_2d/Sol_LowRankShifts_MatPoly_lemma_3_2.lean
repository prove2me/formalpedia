-- Prove2me | solution 1 for LowRankShifts.MatPoly.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:10:59.335512+00:00
-- url     : https://prove2.me/submissions/b5d3191c-657e-4a51-9893-8684b3d7d7c5

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_74.hex_b7.Def_LowRankShifts_MatPoly_Fourier
import Theorems.hex_3c.hex_da.Thm_LowRankShifts_MatPoly_claim_3_1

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

namespace LRS
open LowRankShifts.MatPoly ZamirInversion581.Mult

section generic
variable {α : Type*} [Fintype α] [Nonempty α]

lemma card_pos' : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos

open Classical in
lemma prob_mono (P Q : α → Prop) (h : ∀ x, P x → Q x) : unifProb P ≤ unifProb Q := by
  unfold unifProb
  refine div_le_div_of_nonneg_right ?_ card_pos'.le
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ => h x))

open Classical in
lemma prob_true (Q : α → Prop) (h : ∀ x, Q x) : unifProb Q = 1 := by
  unfold unifProb
  rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ]
  exact div_self card_pos'.ne'

open Classical in
lemma cheb (g : α → ℝ) (δ : ℝ) (hδ : 0 < δ) (v : ℝ) (hv : unifVar g ≤ v) :
    1 - v / δ ^ 2 ≤ unifProb (fun x => unifMean g - δ ≤ g x) := by
  have hc := card_pos' (α := α)
  set a := unifMean g with ha
  have hsplit : (Finset.univ.filter fun x => a - δ ≤ g x).card +
      (Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq, Finset.card_univ]
  have hsplit' : ((Finset.univ.filter fun x => a - δ ≤ g x).card : ℝ) +
      ((Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast hsplit
  have hbad : ((Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card : ℝ) * δ ^ 2 ≤
      ∑ x, (g x - a) ^ 2 := by
    calc ((Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card : ℝ) * δ ^ 2
        = ∑ x ∈ Finset.univ.filter (fun x => ¬ (a - δ ≤ g x)), δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ (a - δ ≤ g x)), (g x - a) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' := (Finset.mem_filter.mp hx).2
          nlinarith
      _ ≤ ∑ x, (g x - a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => sq_nonneg _)
  have hvar : ∑ x, (g x - a) ^ 2 = (Fintype.card α : ℝ) * unifVar g := by
    unfold unifVar
    rw [unifMean, mul_div_cancel₀ _ hc.ne']
  have hδ2 : 0 < δ ^ 2 := by positivity
  unfold unifProb
  have hB : ((Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card : ℝ) / (Fintype.card α : ℝ) ≤
      v / δ ^ 2 := by
    rw [div_le_div_iff₀ hc hδ2]
    have h3 : (Fintype.card α : ℝ) * unifVar g ≤ (Fintype.card α : ℝ) * v :=
      mul_le_mul_of_nonneg_left hv hc.le
    linarith
  have hG : ((Finset.univ.filter fun x => a - δ ≤ g x).card : ℝ) / (Fintype.card α : ℝ) =
      1 - ((Finset.univ.filter fun x => ¬ (a - δ ≤ g x)).card : ℝ) / (Fintype.card α : ℝ) := by
    rw [eq_sub_iff_add_eq, ← add_div, hsplit', div_self hc.ne']
  rw [hG]
  linarith

end generic

section shifts
open Matrix
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin m) (ZMod p)

lemma var_le_sq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g ≤ unifMean fun x => g x ^ 2 := by
  rw [var_formula]
  unfold unifMean
  linarith [sq_nonneg ((∑ x, g x) / (Fintype.card α : ℝ))]

/-- Fourier transform of a shifted function -/
lemma fourier_shift (f : Mat → ℂ) (L W : Mat) :
    LowRankShifts.MatPoly.fourier (fun A => f (A + L)) W =
      LowRankShifts.MatPoly.fourier f W * omegaInvPow (-frob W L) := by
  unfold LowRankShifts.MatPoly.fourier
  rw [← Equiv.sum_comp (Equiv.addRight L) (fun X => f X * omegaInvPow (frob W X)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  show f (A + L) * omegaInvPow (frob W A) =
    f (A + L) * omegaInvPow (frob W (A + L)) * omegaInvPow (-frob W L)
  rw [frob_add, omega_add, mul_assoc, mul_assoc, ← omega_add, add_neg_cancel, omega_zero, mul_one]

variable (r : ℕ)

local notation "UVt" => Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p)

/-- the shift average -/
noncomputable def shiftAvg (f : Mat → ℝ) : Mat → ℝ := fun A =>
  unifMean fun UV : UVt => f (A + UV.1 * UV.2ᵀ)

open Classical in
lemma mu_fourier (W : Mat) :
    LowRankShifts.MatPoly.fourier (fun L => (lowRankLaw n m r L : ℂ)) W =
      (∑ UV : UVt, omegaInvPow (frob W (UV.1 * UV.2ᵀ))) / (Fintype.card UVt : ℂ) := by
  unfold LowRankShifts.MatPoly.fourier lowRankLaw unifProb
  rw [Finset.sum_div, ← Finset.sum_fiberwise Finset.univ (fun UV : UVt => UV.1 * UV.2ᵀ)
    (fun UV => omegaInvPow (frob W (UV.1 * UV.2ᵀ)) / (Fintype.card UVt : ℂ))]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_congr rfl (fun UV hUV => by rw [(Finset.mem_filter.mp hUV).2] :
      ∀ UV ∈ Finset.univ.filter (fun UV : UVt => UV.1 * UV.2ᵀ = L),
        omegaInvPow (frob W (UV.1 * UV.2ᵀ)) / (Fintype.card UVt : ℂ) =
        omegaInvPow (frob W L) / (Fintype.card UVt : ℂ))]
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [div_mul_eq_mul_div, mul_div_assoc]
  congr!

lemma shift_fourier (f : Mat → ℝ) (W : Mat) :
    LowRankShifts.MatPoly.fourier (fun X => ((shiftAvg r f X : ℝ) : ℂ)) W =
      LowRankShifts.MatPoly.fourier (fun X => (f X : ℂ)) W *
        (starRingEnd ℂ) (LowRankShifts.MatPoly.fourier (fun L => (lowRankLaw n m r L : ℂ)) W) := by
  rw [mu_fourier, map_div₀, map_sum, map_natCast, mul_div_assoc', eq_div_iff, Finset.mul_sum]
  · have e : LowRankShifts.MatPoly.fourier (fun X => ((shiftAvg r f X : ℝ) : ℂ)) W *
        (Fintype.card UVt : ℂ) =
        ∑ UV : UVt, LowRankShifts.MatPoly.fourier (fun A => (f (A + UV.1 * UV.2ᵀ) : ℂ)) W := by
      unfold LowRankShifts.MatPoly.fourier
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_mul]
      simp only [shiftAvg, unifMean]
      push_cast
      have hc : (Fintype.card UVt : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    rw [e]
    refine Finset.sum_congr rfl fun UV _ => ?_
    rw [fourier_shift (fun X => (f X : ℂ)), omega_conj]
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma shift_mean (f : Mat → ℝ) : unifMean (shiftAvg r f) = unifMean f := by
  unfold unifMean
  congr 1
  simp only [shiftAvg, unifMean]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h : ∀ UV : UVt, ∑ A : Mat, f (A + UV.1 * UV.2ᵀ) = ∑ A : Mat, f A := fun UV =>
    Equiv.sum_comp (Equiv.addRight (UV.1 * UV.2ᵀ)) f
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card UVt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma shift_var (f : Mat → ℝ) :
    unifVar (shiftAvg r f) ≤ ((p : ℝ) ^ (2 * r))⁻¹ * unifVar f := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [var_fourier, var_fourier, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos hp _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  have hW0 : W ≠ 0 := (Finset.mem_filter.mp hW).2
  have hmu := (LowRankShifts.MatPoly.claim_3_1 (p := p) n m r).2 W hW0
  rw [shift_fourier, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hmu 2
  rw [inv_pow, ← pow_mul, mul_comm r 2] at h2
  exact h2

end shifts
end LRS

open Matrix in
theorem solution {p : ℕ} [Fact p.Prime] (n m r : ℕ)
    (f : Matrix (Fin n) (Fin m) (ZMod p) → ℝ) :
    let α : ℝ := ZamirInversion581.Mult.unifMean f
    let β : ℝ := ZamirInversion581.Mult.unifMean fun X => f X ^ 2
    let q : Matrix (Fin n) (Fin m) (ZMod p) → ℝ := fun A =>
      ZamirInversion581.Mult.unifMean
        fun UV : Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p) =>
          f (A + UV.1 * UV.2ᵀ)
    (∀ δ : ℝ, 0 < δ →
      1 - ((p : ℝ) ^ (2 * r))⁻¹ * β / δ ^ 2 ≤
        ZamirInversion581.Mult.unifProb fun A => α - δ ≤ q A) ∧
    ((∀ X, f X ∈ Set.Icc (0 : ℝ) 1) →
      1 - 4 * ((p : ℝ) ^ (2 * r))⁻¹ / α ≤
        ZamirInversion581.Mult.unifProb fun A => α / 2 ≤ q A) ∧
    ((∀ X, f X ∈ Set.Icc (0 : ℝ) 1) → ∀ ε : ℝ, 0 < ε → 1 / 2 + ε ≤ α →
      1 - 4 * ((p : ℝ) ^ (2 * r))⁻¹ / ε ^ 2 ≤
        ZamirInversion581.Mult.unifProb fun A => 1 / 2 + ε / 2 ≤ q A) := by
  intro α β q
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hP : (0 : ℝ) < ((p : ℝ) ^ (2 * r))⁻¹ := inv_pos.mpr (pow_pos hp _)
  have hq : q = LRS.shiftAvg r f := rfl
  have hmean : ZamirInversion581.Mult.unifMean q = α := by rw [hq]; exact LRS.shift_mean r f
  have hvar : ZamirInversion581.Mult.unifVar q ≤ ((p : ℝ) ^ (2 * r))⁻¹ * β := by
    rw [hq]
    exact (LRS.shift_var r f).trans (mul_le_mul_of_nonneg_left (LRS.var_le_sq f) hP.le)
  have main : ∀ δ : ℝ, 0 < δ →
      1 - ((p : ℝ) ^ (2 * r))⁻¹ * β / δ ^ 2 ≤
        ZamirInversion581.Mult.unifProb fun A => α - δ ≤ q A := by
    intro δ hδ
    have h := LRS.cheb q δ hδ _ hvar
    rw [hmean] at h
    exact h
  have hc : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin m) (ZMod p)) : ℝ) := LRS.card_pos'
  refine ⟨main, ?_, ?_⟩
  · intro hf
    have hα0 : 0 ≤ α := div_nonneg (Finset.sum_nonneg fun X _ => (hf X).1) hc.le
    have hβα : β ≤ α := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun X _ => ?_) hc.le
      nlinarith [(hf X).1, (hf X).2]
    rcases hα0.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, sub_zero]
      refine le_of_eq (LRS.prob_true _ fun A => ?_).symm
      rw [zero_div]
      exact div_nonneg (Finset.sum_nonneg fun UV _ => (hf _).1) (Nat.cast_nonneg _)
    · have h := main (α / 2) (by linarith)
      have hmono : ZamirInversion581.Mult.unifProb (fun A => α - α / 2 ≤ q A) ≤
          ZamirInversion581.Mult.unifProb (fun A => α / 2 ≤ q A) :=
        LRS.prob_mono _ _ fun A hA => by linarith
      refine le_trans ?_ (h.trans hmono)
      have e : ((p : ℝ) ^ (2 * r))⁻¹ * β / (α / 2) ^ 2 ≤ 4 * ((p : ℝ) ^ (2 * r))⁻¹ / α := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        have : ((p : ℝ) ^ (2 * r))⁻¹ * β * α ≤ ((p : ℝ) ^ (2 * r))⁻¹ * α * α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβα hP.le) hpos.le
        nlinarith
      linarith
  · intro hf ε hε hα
    have hβ1 : β ≤ 1 := by
      have : β ≤ (∑ X : Matrix (Fin n) (Fin m) (ZMod p), (1 : ℝ)) /
          (Fintype.card (Matrix (Fin n) (Fin m) (ZMod p)) : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun X _ => ?_) hc.le
        nlinarith [(hf X).1, (hf X).2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hc.ne'] at this
      exact this
    have h := main (ε / 2) (by linarith)
    have hmono : ZamirInversion581.Mult.unifProb (fun A => α - ε / 2 ≤ q A) ≤
        ZamirInversion581.Mult.unifProb (fun A => 1 / 2 + ε / 2 ≤ q A) :=
      LRS.prob_mono _ _ fun A hA => by linarith
    refine le_trans ?_ (h.trans hmono)
    have e : ((p : ℝ) ^ (2 * r))⁻¹ * β / (ε / 2) ^ 2 ≤ 4 * ((p : ℝ) ^ (2 * r))⁻¹ / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((p : ℝ) ^ (2 * r))⁻¹ * β ≤ ((p : ℝ) ^ (2 * r))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hβ1 hP.le
      nlinarith [sq_nonneg ε]
    linarith
