-- Prove2me | solution 1 for NullConeMarkedExterior.fixed_clock_projection_replica_retention
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T01:42:49.243463+00:00
-- url     : https://prove2.me/submissions/4fb3bffb-8c9c-49b1-9de7-f86b38fb25ec

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Matrix MatrixOrder ComplexOrder

private theorem purity_sandwich {z x z' x' retained : ℝ}
    (hr : 0 < retained) (hz : 0 < z) (hx' : 0 ≤ x')
    (hiz : retained * z ≤ z') (hoz : z' ≤ z)
    (hix : retained^2 * x ≤ x') (hox : x' ≤ x) :
    retained^2 * (x / z^2) ≤ x' / z'^2 ∧
      x' / z'^2 ≤ (x / z^2) / retained^2 := by
  have hz' : 0 < z' := (mul_pos hr hz).trans_le hiz
  have hx : 0 ≤ x := hx'.trans hox
  have he1 : z'^2 ≤ z^2 := (sq_le_sq₀ hz'.le hz.le).2 hoz
  have he2 : (retained * z)^2 ≤ z'^2 :=
    (sq_le_sq₀ (mul_pos hr hz).le hz'.le).2 hiz
  constructor
  · calc
      _ = (retained^2 * x) / z^2 := by ring
      _ ≤ x' / z^2 := div_le_div_of_nonneg_right hix (sq_nonneg _)
      _ ≤ x' / z'^2 := div_le_div_of_nonneg_left hx' (sq_pos_of_pos hz') he1
  · calc
      _ ≤ x / z'^2 := div_le_div_of_nonneg_right hox (sq_nonneg _)
      _ ≤ x / (retained * z)^2 :=
        div_le_div_of_nonneg_left hx (sq_pos_of_pos (mul_pos hr hz)) he2
      _ = _ := by
        field_simp [ne_of_gt hr, ne_of_gt hz]

private theorem projection_gram_loss {m n : Type*} [Fintype m] [DecidableEq m] (E : Matrix m m ℂ) (V : Matrix m n ℂ)
    (hE : Eᴴ = E) (hP : E * E = E) :
    Vᴴ * V - Vᴴ * E * V = ((1 - E) * V)ᴴ * ((1 - E) * V) := by
  have hzero : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have hp : (1 - E)ᴴ * (1 - E) = 1 - E := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hE,
      Matrix.sub_mul, Matrix.one_mul, hzero, sub_zero]
  calc
    _ = Vᴴ * ((1 - E) * V) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    _ = Vᴴ * ((1 - E)ᴴ * (1 - E)) * V := by
      rw [hp, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem trace_positive_product {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hS, Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle']
  simpa [Matrix.mul_assoc] using (hA.mul_mul_conjTranspose_same S).trace_nonneg

private theorem positive_square_trace_mono {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (B - A).PosSemidef) :
    Matrix.trace (A * A) ≤ Matrix.trace (B * B) := by
  apply sub_nonneg.mp
  have hidentity : B * B - A * A = (B - A) * B + A * (B - A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← Matrix.trace_sub, hidentity, Matrix.trace_add]
  exact add_nonneg (trace_positive_product _ _ hAB hB) (trace_positive_product _ _ hA hAB)

private theorem trace_re_smul {n : Type*} [Fintype n]
    (t : ℝ) (A : Matrix n n ℂ) : (Matrix.trace (t • A)).re = t * (Matrix.trace A).re := by
  rw [Matrix.trace_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem solution {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (E : Matrix m m ℂ) (V : Matrix m n ℂ) (δ : ℝ)
    (hE : Eᴴ = E) (hE2 : E * E = E) (hδ : 0 ≤ δ ∧ δ < 1)
    (hz : 0 < (Matrix.trace (Vᴴ * V)).re)
    (hloss : (δ • (Vᴴ * V) - (Vᴴ * V - Vᴴ * E * V)).PosSemidef) :
    let G := Vᴴ * V
    let R := Vᴴ * E * V
    let z := (Matrix.trace G).re
    let z' := (Matrix.trace R).re
    let x := (Matrix.trace (G * G)).re
    let x' := (Matrix.trace (R * R)).re
    G - R = ((1 - E) * V)ᴴ * ((1 - E) * V) ∧
      (1 - δ) * z ≤ z' ∧ z' ≤ z ∧
      (1 - δ)^2 * x ≤ x' ∧ x' ≤ x ∧
      (1 - δ)^2 * (x / z^2) ≤ x' / z'^2 ∧
      x' / z'^2 ≤ (x / z^2) / (1 - δ)^2 := by
  classical
  let G := Vᴴ * V
  let R := Vᴴ * E * V
  let retained : ℝ := 1 - δ
  have hr : 0 < retained := sub_pos.mpr hδ.2
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hR_eq : (E * V)ᴴ * (E * V) = R := by
    dsimp only [R]
    rw [Matrix.conjTranspose_mul, hE, Matrix.mul_assoc Vᴴ E (E * V),
      ← Matrix.mul_assoc E E V, hE2, ← Matrix.mul_assoc]
  have hR : R.PosSemidef :=
    hR_eq ▸ Matrix.posSemidef_conjTranspose_mul_self (E * V)
  have hdiscard : G - R = ((1 - E) * V)ᴴ * ((1 - E) * V) :=
    projection_gram_loss E V hE hE2
  have hRg : (G - R).PosSemidef :=
    hdiscard.symm ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have hscaled : (retained • G).PosSemidef := hG.smul hr.le
  have hgr : (R - retained • G).PosSemidef := by
    have hidentity : R - retained • G = δ • G - (G - R) := by
      dsimp only [retained]
      rw [sub_smul, one_smul]
      abel
    rw [hidentity]
    exact hloss
  have hiz : retained * (Matrix.trace G).re ≤ (Matrix.trace R).re := by
    have h := (Complex.nonneg_iff.mp hgr.trace_nonneg).1
    rw [Matrix.trace_sub, Complex.sub_re, trace_re_smul] at h
    exact sub_nonneg.mp h
  have hoz : (Matrix.trace R).re ≤ (Matrix.trace G).re := by
    have h := (Complex.nonneg_iff.mp hRg.trace_nonneg).1
    rw [Matrix.trace_sub, Complex.sub_re] at h
    exact sub_nonneg.mp h
  have hix : retained^2 * (Matrix.trace (G * G)).re ≤ (Matrix.trace (R * R)).re := by
    have h := (Complex.le_def.mp (positive_square_trace_mono _ _ hscaled hR hgr)).1
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, trace_re_smul] at h
  have hox : (Matrix.trace (R * R)).re ≤ (Matrix.trace (G * G)).re :=
    (Complex.le_def.mp (positive_square_trace_mono R G hR hG hRg)).1
  have hx' : 0 ≤ (Matrix.trace (R * R)).re :=
    (Complex.nonneg_iff.mp (trace_positive_product R R hR hR)).1
  obtain ⟨hlower, hupper⟩ := purity_sandwich hr hz hx' hiz hoz hix hox
  exact ⟨hdiscard, hiz, hoz, hix, hox, hlower, hupper⟩
