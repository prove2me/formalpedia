-- Prove2me | solution 1 for RomanivSagan2026.local_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T13:49:46.858397+00:00
-- url     : https://prove2.me/submissions/2a02599d-40ee-4f01-a1c9-b7676e4318e9

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib
open Polynomial

namespace RomanivSagan2026.LDLib

theorem det_unit_of_coprime {k : Type*} [Field k] {n : ℕ} (B : Matrix (Fin n) (Fin n) k)
    (q : k[X]) (h : IsCoprime q B.charpoly) : IsUnit (aeval B q).det := by
  obtain ⟨u, v, huv⟩ := h
  have h1 : aeval B u * aeval B q = 1 := by
    have := congrArg (aeval B) huv
    simpa [map_add, map_mul, Matrix.aeval_self_charpoly] using this
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  exact IsUnit.of_mul_eq_one_right _ h2

theorem field_step {k : Type*} [Field k] {n : ℕ} (B : Matrix (Fin n) (Fin n) k)
    (c : k) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ q : k[X], IsUnit (aeval B q).det ∧ IsUnit (aeval B (X - q)).det := by
  have hne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  obtain ⟨g, hg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hne (1 : k)
  obtain ⟨a, b, hab⟩ := ((irreducible_X_sub_C (1 : k)).coprime_iff_not_dvd).2 hndvd
  have hc'' : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have i1 : C c⁻¹ * C c = (1 : k[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  have i2 : C (1 - c)⁻¹ * (1 - C c) = (1 : k[X]) := by
    rw [← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ hc'', C_1]
  rw [C_1] at hab hg
  set q : k[X] := 1 + (C c - 1) * g * b with hq
  refine ⟨q, det_unit_of_coprime B q ?_, det_unit_of_coprime B (X - q) ?_⟩
  · rw [hg]
    refine IsCoprime.mul_right (IsCoprime.pow_right ?_) ?_
    · refine ⟨C c⁻¹, C c⁻¹ * (C c - 1) * a, ?_⟩
      rw [hq]
      linear_combination C c⁻¹ * (C c - 1) * hab + i1
    · exact ⟨1, -((C c - 1) * b), by rw [hq]; ring⟩
  · rw [hg]
    refine IsCoprime.mul_right (IsCoprime.pow_right ?_) ?_
    · refine ⟨C (1 - c)⁻¹, -(C (1 - c)⁻¹ * (1 + (C c - 1) * a)), ?_⟩
      rw [hq]
      linear_combination (-(C (1 - c)⁻¹ * (C c - 1))) * hab + i2
    · exact ⟨a, b + a * (C c - 1) * b, by rw [hq]; linear_combination hab⟩

theorem map_det_aeval {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : R[X]) :
    Ideal.Quotient.mk I (aeval A P).det =
      (aeval (A.map (Ideal.Quotient.mk I)) (P.map (Ideal.Quotient.mk I))).det := by
  rw [RingHom.map_det]
  congr 1
  refine map_aeval_eq_aeval_map (φ := Ideal.Quotient.mk I)
    (ψ := (Ideal.Quotient.mk I).mapMatrix) ?_ P A
  ext r i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem commute_aeval {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : R[X]) : aeval A P * A = A * aeval A P := by
  have h1 : aeval A (P * X) = aeval A P * A := by rw [map_mul, aeval_X]
  have h2 : aeval A (X * P) = A * aeval A P := by rw [map_mul, aeval_X]
  rw [← h1, ← h2, mul_comm]

end RomanivSagan2026.LDLib

open RomanivSagan2026.LDLib in
theorem solution {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    (h3 : ∀ I : Ideal R, I.IsMaximal → ∃ c : R, c ∉ I ∧ c - 1 ∉ I)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    RomanivSagan2026.IsStrongly2Good A := by
  have key : ∀ I : MaximalSpectrum R, ∃ Q : R[X],
      IsUnit (aeval (A.map (Ideal.Quotient.mk I.asIdeal)) (Q.map (Ideal.Quotient.mk I.asIdeal))).det ∧
      IsUnit (aeval (A.map (Ideal.Quotient.mk I.asIdeal))
        (X - Q.map (Ideal.Quotient.mk I.asIdeal))).det := by
    intro I
    have : I.asIdeal.IsMaximal := I.isMaximal
    let : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    obtain ⟨c, hc, hc1⟩ := h3 I.asIdeal I.isMaximal
    have hc0' : Ideal.Quotient.mk I.asIdeal c ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hc1' : Ideal.Quotient.mk I.asIdeal c ≠ 1 := by
      intro h
      apply hc1
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h, map_one, sub_self]
    obtain ⟨q, hq1, hq2⟩ := field_step (A.map (Ideal.Quotient.mk I.asIdeal)) _ hc0' hc1'
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective q
    exact ⟨Q, hq1, hq2⟩
  choose Q hQ using key
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun I : MaximalSpectrum R => Ideal.map (C : R →+* R[X]) I.asIdeal)) := by
    intro I J hIJ
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
      Ideal.IsMaximal.coprime_of_ne I.isMaximal J.isMaximal
        (fun h => hIJ (MaximalSpectrum.ext h)), Ideal.map_top]
  obtain ⟨P, hP⟩ := Ideal.exists_forall_sub_mem_ideal hcop Q
  have hmap : ∀ I : MaximalSpectrum R,
      P.map (Ideal.Quotient.mk I.asIdeal) = (Q I).map (Ideal.Quotient.mk I.asIdeal) := by
    intro I
    ext m
    rw [coeff_map, coeff_map, Ideal.Quotient.eq, ← coeff_sub]
    exact Ideal.mem_map_C_iff.1 (hP I) m
  have unit_of : ∀ d : R, (∀ I : MaximalSpectrum R, Ideal.Quotient.mk I.asIdeal d ≠ 0) →
      IsUnit d := by
    intro d hd
    by_contra hnu
    have hspan : Ideal.span {d} ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hspan
    apply hd ⟨M, hM⟩
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.mem_span_singleton_self d)
  have hU : IsUnit (aeval A P) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine unit_of _ (fun I => ?_)
    have : I.asIdeal.IsMaximal := I.isMaximal
    let : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    rw [map_det_aeval, hmap I]
    exact (hQ I).1.ne_zero
  have hV : IsUnit (A - aeval A P) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine unit_of _ (fun I => ?_)
    have : I.asIdeal.IsMaximal := I.isMaximal
    let : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have hX : A - aeval A P = aeval A (X - P) := by rw [map_sub, aeval_X]
    rw [hX, map_det_aeval, Polynomial.map_sub, Polynomial.map_X, hmap I]
    exact (hQ I).2.ne_zero
  refine ⟨aeval A P, A - aeval A P, hU, hV, by abel, ?_⟩
  rw [mul_sub, sub_mul, commute_aeval]
