-- Prove2me | solution 1 for Romaniv2026ClearRings.M2_int_isClearRing
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:30:31.757135+00:00
-- url     : https://prove2.me/submissions/de849a29-58e2-4b9b-9108-836181df86f9

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace RomAux

open Matrix Romaniv2026ClearRings

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

theorem mat2_ext {A B : M2} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem isUnit_of_det_one {A : M2} (h : A.det = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, h]
  exact isUnit_one

theorem isUnit_of_det_neg_one {A : M2} (h : A.det = -1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, h]
  exact isUnit_one.neg

/-- `A` is equivalent (by invertible row and column operations) to a diagonal matrix. -/
def Diag (A : M2) : Prop :=
  ∃ P Q : M2, IsUnit P ∧ IsUnit Q ∧ ∃ x y : ℤ, P * A * Q = !![x, 0; 0, y]

theorem Diag.of_mul {A P' Q' : M2} (hP : IsUnit P') (hQ : IsUnit Q') (h : Diag (P' * A * Q')) :
    Diag A := by
  obtain ⟨P, Q, hP1, hQ1, x, y, hxy⟩ := h
  exact ⟨P * P', Q' * Q, hP1.mul hP, hQ.mul hQ1, x, y, by rw [← hxy]; simp only [mul_assoc]⟩

/-- Column Bezout step: an invertible `Q` with `(a, b) Q = (g, 0)`, `|g| = gcd (a, b)`. -/
theorem colBezout (a b : ℤ) : ∃ (Q : M2) (g : ℤ), IsUnit Q ∧ g.natAbs = Int.gcd a b ∧
    a * Q 0 0 + b * Q 1 0 = g ∧ a * Q 0 1 + b * Q 1 1 = 0 := by
  by_cases h0 : (Int.gcd a b : ℤ) = 0
  · have h0' : Int.gcd a b = 0 := by exact_mod_cast h0
    have hab := Int.gcd_eq_zero_iff.1 h0'
    refine ⟨1, 0, isUnit_one, ?_, ?_, ?_⟩
    · rw [h0']; rfl
    · rw [hab.1, hab.2]; simp
    · rw [hab.1, hab.2]; simp
  · obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    have hbez := Int.gcd_eq_gcd_ab a b
    have hdet : Int.gcdA a b * a' + Int.gcdB a b * b' = 1 := by
      have h1 : (Int.gcd a b : ℤ) * (Int.gcdA a b * a' + Int.gcdB a b * b') =
          (Int.gcd a b : ℤ) * 1 := by
        have h2 : (Int.gcd a b : ℤ) * (Int.gcdA a b * a' + Int.gcdB a b * b') =
            ((Int.gcd a b : ℤ) * a') * Int.gcdA a b + ((Int.gcd a b : ℤ) * b') * Int.gcdB a b := by
          ring
        rw [h2, ← ha', ← hb', mul_one]
        exact hbez.symm
      exact mul_left_cancel₀ h0 h1
    refine ⟨!![Int.gcdA a b, -b'; Int.gcdB a b, a'], (Int.gcd a b : ℤ), ?_, ?_, ?_, ?_⟩
    · apply isUnit_of_det_one
      rw [Matrix.det_fin_two_of]
      linarith
    · exact Int.natAbs_natCast _
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact hbez.symm
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have e1 : a * -b' = -((Int.gcd a b : ℤ) * a' * b') := by
        conv_lhs => rw [ha']
        ring
      have e2 : b * a' = (Int.gcd a b : ℤ) * a' * b' := by
        conv_lhs => rw [hb']
        ring
      rw [e1, e2]
      ring

/-- Row Bezout step: an invertible `P` with `P (a, c)ᵀ = (g, 0)ᵀ`, `|g| = gcd (a, c)`. -/
theorem rowBezout (a c : ℤ) : ∃ (P : M2) (g : ℤ), IsUnit P ∧ g.natAbs = Int.gcd a c ∧
    P 0 0 * a + P 0 1 * c = g ∧ P 1 0 * a + P 1 1 * c = 0 := by
  obtain ⟨Q, g, hQ, hg, h1, h2⟩ := colBezout a c
  refine ⟨Qᵀ, g, ?_, hg, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hQ
  · simp only [Matrix.transpose_apply]
    linarith
  · simp only [Matrix.transpose_apply]
    linarith

theorem diag_lower : ∀ n : ℕ, ∀ g c d : ℤ, g.natAbs = n → Diag !![g, 0; c, d] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g c d hn
    by_cases hg0 : g = 0
    · subst hg0
      obtain ⟨Q, g', hQ, -, hq1, hq2⟩ := colBezout c d
      apply Diag.of_mul (P' := !![0, 1; 1, 0]) (Q' := Q)
        (isUnit_of_det_neg_one (by rw [Matrix.det_fin_two_of]; norm_num)) hQ
      refine ⟨1, 1, isUnit_one, isUnit_one, g', 0, ?_⟩
      rw [one_mul, mul_one]
      apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hq1, hq2]
    · by_cases hdvd : g ∣ c
      · obtain ⟨k, hk⟩ := hdvd
        apply Diag.of_mul (P' := !![1, 0; -k, 1]) (Q' := 1)
          (isUnit_of_det_one (by rw [Matrix.det_fin_two_of]; ring)) isUnit_one
        refine ⟨1, 1, isUnit_one, isUnit_one, g, d, ?_⟩
        rw [one_mul, mul_one, mul_one]
        apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hk]
        ring
      · obtain ⟨P, g', hP, hg', hp1, hp2⟩ := rowBezout g c
        obtain ⟨Q, g'', hQ, hg'', hq1, hq2⟩ := colBezout g' (P 0 1 * d)
        apply Diag.of_mul hP hQ
        have e1 : P * !![g, 0; c, d] = !![g', P 0 1 * d; 0, P 1 1 * d] := by
          apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hp1, hp2]
        have e2 : !![g', P 0 1 * d; 0, P 1 1 * d] * Q =
            !![g'', 0; P 1 1 * d * Q 1 0, P 1 1 * d * Q 1 1] := by
          apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hq1, hq2]
        rw [e1, e2]
        have hgpos : 0 < g.natAbs := Int.natAbs_pos.2 hg0
        have hlt1 : Int.gcd g c < g.natAbs := by
          have hle : Nat.gcd g.natAbs c.natAbs ≤ g.natAbs := Nat.gcd_le_left _ hgpos
          have hne : Nat.gcd g.natAbs c.natAbs ≠ g.natAbs := by
            intro heq
            have hd : g.natAbs ∣ c.natAbs := Nat.gcd_eq_left_iff_dvd.1 heq
            exact hdvd (Int.natAbs_dvd_natAbs.1 hd)
          exact lt_of_le_of_ne hle hne
        have hg'pos : 0 < g'.natAbs := by
          rw [hg']
          exact Nat.gcd_pos_of_pos_left _ hgpos
        have hle2 : Int.gcd g' (P 0 1 * d) ≤ g'.natAbs := Nat.gcd_le_left _ hg'pos
        exact ih g''.natAbs (by omega) g'' _ _ rfl

theorem all_diag (A : M2) : Diag A := by
  obtain ⟨Q, g, hQ, -, hq1, hq2⟩ := colBezout (A 0 0) (A 0 1)
  apply Diag.of_mul (P' := 1) isUnit_one hQ
  have e : 1 * A * Q =
      !![g, 0; A 1 0 * Q 0 0 + A 1 1 * Q 1 0, A 1 0 * Q 0 1 + A 1 1 * Q 1 1] := by
    rw [one_mul]
    apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hq1, hq2]
  rw [e]
  exact diag_lower _ g _ _ rfl

/-- Every diagonal matrix in `M₂(ℤ)` is a sum of two units. -/
theorem diag_twoGood (x y : ℤ) : IsTwoGood (!![x, 0; 0, y] : M2) :=
  ⟨!![x, 1; 1, 0], !![0, -1; -1, y],
    isUnit_of_det_neg_one (by rw [Matrix.det_fin_two_of]; ring),
    isUnit_of_det_neg_one (by rw [Matrix.det_fin_two_of]; ring),
    by apply mat2_ext <;> simp⟩

end RomAux

open Romaniv2026ClearRings
open Matrix

theorem solution : IsClearRing (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro A
  obtain ⟨P, Q, hP, hQ, x, y, h⟩ := RomAux.all_diag A
  obtain ⟨U1, U2, h1, h2, h12⟩ := RomAux.diag_twoGood x y
  obtain ⟨P', hPP', hP'P⟩ : ∃ P' : Matrix (Fin 2) (Fin 2) ℤ, P * P' = 1 ∧ P' * P = 1 := by
    obtain ⟨Pu, rfl⟩ := hP
    exact ⟨↑Pu⁻¹, Pu.mul_inv, Pu.inv_mul⟩
  obtain ⟨Q', hQQ', hQ'Q⟩ : ∃ Q' : Matrix (Fin 2) (Fin 2) ℤ, Q * Q' = 1 ∧ Q' * Q = 1 := by
    obtain ⟨Qu, rfl⟩ := hQ
    exact ⟨↑Qu⁻¹, Qu.mul_inv, Qu.inv_mul⟩
  have hP' : IsUnit P' := ⟨⟨P', P, hP'P, hPP'⟩, rfl⟩
  have hQ' : IsUnit Q' := ⟨⟨Q', Q, hQ'Q, hQQ'⟩, rfl⟩
  have hA : A = P' * (P * A * Q) * Q' := by
    have e : P' * (P * A * Q) * Q' = (P' * P) * A * (Q * Q') := by noncomm_ring
    rw [e, hP'P, hQQ', one_mul, mul_one]
  have hu1 : IsUnit (P' * U1 * Q') := (hP'.mul h1).mul hQ'
  have hu2 : IsUnit (P' * U2 * Q') := (hP'.mul h2).mul hQ'
  refine ⟨P' * U1 * Q', P' * U2 * Q', ?_, hu2, ?_⟩
  · obtain ⟨w, hw⟩ := hu1
    rw [← hw]
    exact ⟨↑w⁻¹, w⁻¹.isUnit, by rw [w.mul_inv, one_mul]⟩
  · rw [hA, h, h12]
    noncomm_ring
