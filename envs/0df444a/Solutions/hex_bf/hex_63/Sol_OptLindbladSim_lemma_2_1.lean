-- Prove2me | solution 1 for OptLindbladSim.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:04:58.463839+00:00
-- url     : https://prove2.me/submissions/3f99086d-4352-40ed-ab4b-76b30c815ec7

import Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation

set_option linter.unusedSectionVars false

namespace Lemma21Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The embedding `|0⟩_E ⊗ I_S`. -/
def Z0 : Matrix (Lab m × ι) ι ℂ := fun x y => if x.1 = 0 ∧ x.2 = y then 1 else 0

lemma Z0_mul_apply {α : Type} [Fintype α] (X : Matrix ι α ℂ) (k : Lab m) (i : ι) (y : α) :
    (Z0 (m := m) (ι := ι) * X) (k, i) y = if k = 0 then X i y else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [Matrix.mul_apply, Z0]
  · simp [Matrix.mul_apply, Z0, hk]

lemma Z0H_Z0 : (Z0 (m := m) (ι := ι))ᴴ * Z0 (m := m) (ι := ι) = 1 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Z0, ite_and]
  rw [Finset.sum_eq_single (0 : Lab m)]
  · by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hab, Ne.symm hab]
  · intro k _ hk; simp [hk]
  · simp

lemma stackB_zero (L : Fin m → Op ι) (x y : ι) : stackB L (0, x) y = 0 := by
  simp [stackB]

lemma Jdel_zero (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (x y : ι) : Jdel δ H L (0, x) y = 0 := by
  simp [Jdel, Matrix.mul_apply, stackB_zero]

lemma Z0H_J (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) :
    (Z0 (m := m) (ι := ι))ᴴ * Jdel δ H L = 0 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Z0,
    Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  by_cases hk : k = 0
  · subst hk; simp [Jdel_zero]
  · simp [hk]

lemma W_eq (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) :
    Wdel δ H L = Z0 (m := m) (ι := ι) * Ndel δ H L + Jdel δ H L := by
  funext x y
  rcases x with ⟨k, i⟩
  rw [Matrix.add_apply, Z0_mul_apply]
  simp [Wdel]

/-- `K + K† = B†B`. -/
lemma Kop_add_conj (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    Kop H L + (Kop H L)ᴴ = (stackB L)ᴴ * stackB L := by
  unfold Kop
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hI, h2]
  module

lemma det_ne_zero (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    (1 + (t : ℂ) • Kop H L).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  set A := 1 + (t : ℂ) • Kop H L with hA
  have hsum : A + Aᴴ = 1 + 1 + (t : ℂ) • ((stackB L)ᴴ * stackB L) := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, ← Kop_add_conj H L hH]
    module
  have hpd : (A + Aᴴ).PosDef := by
    rw [hsum]
    refine Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.add Matrix.PosDef.one) ?_
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast ht)
  have h0 : star v ⬝ᵥ ((A + Aᴴ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, hAv, dotProduct_zero, zero_add,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hAv, star_zero,
      zero_dotProduct]
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [h0] at hpos
  exact lt_irrefl _ hpos

lemma NJ_identity (δ : ℝ) (hδ : 0 ≤ δ) (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    (Ndel δ H L)ᴴ * Ndel δ H L + (Jdel δ H L)ᴴ * Jdel δ H L = 1 := by
  set s : ℂ := ((δ / 2 : ℝ) : ℂ) with hs
  set K := Kop H L with hK
  set B := stackB L with hB
  set R := Rdel δ H L with hR
  have hR' : R = (1 + s • K)⁻¹ := rfl
  have hdet := det_ne_zero H L hH (δ / 2) (by positivity)
  have hAR : (1 + s • K) * R = 1 := by
    rw [hR']
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hN : Ndel δ H L = (1 - s • K) * R := rfl
  have hJ : Jdel δ H L = ((Real.sqrt δ : ℝ) : ℂ) • (B * R) := rfl
  have hss : star s = s := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  have hrr : star ((Real.sqrt δ : ℝ) : ℂ) * ((Real.sqrt δ : ℝ) : ℂ) = 2 * s := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ, hs]
    push_cast
    ring
  have hrr' : ((Real.sqrt δ : ℝ) : ℂ) * star ((Real.sqrt δ : ℝ) : ℂ) = 2 * s := by
    rw [mul_comm, hrr]
  have hBB : Bᴴ * B = K + Kᴴ := (Kop_add_conj H L hH).symm
  have key : (1 - s • K)ᴴ * (1 - s • K) + (2 * s) • (Bᴴ * B) = (1 + s • K)ᴴ * (1 + s • K) := by
    rw [hBB]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hss, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  calc (Ndel δ H L)ᴴ * Ndel δ H L + (Jdel δ H L)ᴴ * Jdel δ H L
      = Rᴴ * ((1 - s • K)ᴴ * (1 - s • K) + (2 * s) • (Bᴴ * B)) * R := by
        rw [hN, hJ]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, hrr, hrr', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Rᴴ * ((1 + s • K)ᴴ * (1 + s • K)) * R := by rw [key]
    _ = ((1 + s • K) * R)ᴴ * ((1 + s • K) * R) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hAR, Matrix.conjTranspose_one, Matrix.one_mul]

lemma W_zero (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (x z : ι) :
    Wdel δ H L (0, x) z = Ndel δ H L x z := by
  simp [Wdel, Jdel_zero]

lemma W_succ (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (j : Fin m) (x z : ι) :
    Wdel δ H L (j.succ, x) z = Jdel δ H L (j.succ, x) z := by
  simp [Wdel, Fin.succ_ne_zero]

lemma W_isometry (δ : ℝ) (hδ : 0 ≤ δ) (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    (Wdel δ H L)ᴴ * Wdel δ H L = 1 := by
  rw [W_eq]
  set N := Ndel δ H L
  set J := Jdel δ H L
  set Z := Z0 (m := m) (ι := ι)
  have h1 : (Z * N + J)ᴴ * (Z * N + J) =
      Nᴴ * ((Zᴴ * Z) * N) + Nᴴ * (Zᴴ * J) + (Zᴴ * J)ᴴ * N + Jᴴ * J := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [h1, Z0H_Z0, Z0H_J, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.conjTranspose_zero,
    Matrix.zero_mul, add_zero]
  exact NJ_identity δ hδ H L hH

lemma Phi_kraus (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (ρ : Op ι) :
    Phi δ H L ρ = Ndel δ H L * ρ * (Ndel δ H L)ᴴ + traceE (Jdel δ H L * ρ * (Jdel δ H L)ᴴ) := by
  funext x y
  simp only [Phi, traceE, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, W_zero, W_succ,
    Matrix.conjTranspose_apply, Jdel_zero, star_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add]

end Lemma21Aux

open Lemma21Aux in
/-- Lemma 2.1 (Rational CPTP step), arXiv:2609.18757v2, p. 11: for Hermitian `H`, any jump
operators and every step `δ ≥ 0`, `W_δ` is an isometry, `Φ_δ(ρ) = N_δρN_δ† + Tr_E(J_δρJ_δ†)` (24),
and `Φ_δ` is CPTP. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : Op ι) (L : Fin m → Op ι)
    (hH : H.IsHermitian) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsIsometry (Wdel δ H L) ∧
      (∀ ρ : Op ι, Phi δ H L ρ =
        Ndel δ H L * ρ * (Ndel δ H L)ᴴ + traceE (Jdel δ H L * ρ * (Jdel δ H L)ᴴ)) ∧
      channel (Phi δ H L) := by
  have hiso := W_isometry δ hδ H L hH
  refine ⟨hiso, Phi_kraus δ H L, ?_⟩
  refine ⟨m + 1, fun j => Matrix.of fun x y => Wdel δ H L (j, x) y, ?_, ?_⟩
  · rw [← hiso]
    funext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.of_apply]
  · intro X
    funext x y
    simp only [Phi, traceE, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
