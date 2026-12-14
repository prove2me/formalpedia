-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.lemma_2_23
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:04:29.613712+00:00
-- url     : https://prove2.me/submissions/542f04bc-7189-4bde-a8fa-19432a0920f3

import Mathlib
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization

open Polynomial

open SparseLowFactors.BoundedDeg

namespace P2M_64a9d474

/-- `scaleRoots` written as an explicit sum over `range (natDegree + 1)`. -/
lemma scaleRoots_eq_sum {R : Type*} [CommRing R] (p : R[X]) (s : R) :
    p.scaleRoots s =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * s ^ (p.natDegree - i)) * X ^ i := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow (p.scaleRoots s)]
  rw [natDegree_scaleRoots]
  simp only [coeff_scaleRoots]

/-- `C f_d * normalize f = scaleRoots f f_d`. -/
lemma C_lc_mul_normalize {R : Type*} [CommRing R] (f : R[X]) :
    C f.leadingCoeff * SparseLowFactors.BoundedDeg.normalize f = f.scaleRoots f.leadingCoeff := by
  rw [scaleRoots_eq_sum, Finset.sum_range_succ, SparseLowFactors.BoundedDeg.normalize, mul_add,
    Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← mul_assoc, ← C_mul]
    have : f.natDegree - i = (f.natDegree - 1 - i) + 1 := by omega
    congr 2
    rw [this, pow_succ]
    ring
  · simp

/-- If `lc p ∣ s`, then `C (lc p)` divides `scaleRoots p s`. -/
lemma C_dvd_scaleRoots {R : Type*} [CommRing R] {p : R[X]} {s : R} (hs : p.leadingCoeff ∣ s) :
    C p.leadingCoeff ∣ p.scaleRoots s := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_scaleRoots]
  rcases lt_trichotomy i p.natDegree with h | h | h
  · apply Dvd.dvd.mul_left
    exact dvd_pow hs (by omega)
  · subst h
    exact Dvd.intro _ rfl
  · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
    exact dvd_zero _

end P2M_64a9d474

open P2M_64a9d474

theorem solution (F : Type) [Field F] (n : ℕ) (f g : Polynomial (MvPolynomial (Fin n) F))
    (hf : f.leadingCoeff ≠ 0) (hg : g.leadingCoeff ≠ 0) (hdiv : g ∣ f) :
    ∃ ghat : Polynomial (MvPolynomial (Fin n) F),
      C g.leadingCoeff * ghat =
        ∑ i ∈ Finset.range (g.natDegree + 1),
          C (g.coeff i * f.leadingCoeff ^ (g.natDegree - i)) * X ^ i ∧
      ghat ∣ normalize f := by
  obtain ⟨h, rfl⟩ := hdiv
  have hlc : (g * h).leadingCoeff = g.leadingCoeff * h.leadingCoeff := leadingCoeff_mul g h
  obtain ⟨ghat, hghat⟩ := C_dvd_scaleRoots (p := g) (s := (g * h).leadingCoeff)
    (by rw [hlc]; exact dvd_mul_right _ _)
  obtain ⟨hhat, hhhat⟩ := C_dvd_scaleRoots (p := h) (s := (g * h).leadingCoeff)
    (by rw [hlc]; exact dvd_mul_left _ _)
  refine ⟨ghat, ?_, ?_⟩
  · rw [← hghat, scaleRoots_eq_sum]
  · have key : C (g * h).leadingCoeff * SparseLowFactors.BoundedDeg.normalize (g * h) =
        C (g * h).leadingCoeff * (ghat * hhat) := by
      rw [C_lc_mul_normalize, mul_scaleRoots_of_noZeroDivisors, hghat, hhhat, hlc, C_mul]
      ring
    have hC : C (g * h).leadingCoeff ≠ 0 := by rwa [Ne, C_eq_zero]
    rw [mul_left_cancel₀ hC key]
    exact dvd_mul_right _ _

