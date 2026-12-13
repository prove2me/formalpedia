-- Prove2me | solution 1 for QBehNSA.lemma_S1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:27:17.470481+00:00
-- url     : https://prove2.me/submissions/b00c83b6-c894-4c71-890a-a5408f717702

import Mathlib

theorem w14_QBehNSA_lemma_S1_aux {R : Type*} [Ring R] [Algebra ℂ R] (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) (a b : ℂ) (hab : a + b = 2) (hc : a * b ≠ 0)
    (h : IsUnit (b • (1 : R) - (P + Q))) : IsUnit (a • (1 : R) - (P + Q)) := by
  obtain ⟨⟨S, U, hSU, hUS⟩, hS⟩ := h
  simp only at hS
  subst hS
  have hb : b = 2 - a := by linear_combination hab
  subst hb
  have hP' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  have hQ' : ∀ x, Q * (Q * x) = Q * x := fun x => by rw [← mul_assoc, hQ]
  set S := (2 - a) • (1 : R) - (P + Q) with hSdef
  set T := a • (1 : R) - (P + Q) with hTdef
  set D := P - Q with hDdef
  have hTD : T * D = -(D * S) := by
    simp only [hTdef, hDdef, hSdef, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hP, hQ]
    module
  have hDT : D * T = -(S * D) := by
    simp only [hTdef, hDdef, hSdef, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hP, hQ]
    module
  have hTS : T * S + D * D = (a * (2 - a)) • (1 : R) := by
    simp only [hTdef, hDdef, hSdef, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hP, hQ, smul_add, smul_sub, smul_smul]
    module
  have hST : S * T + D * D = (a * (2 - a)) • (1 : R) := by
    simp only [hTdef, hDdef, hSdef, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hP, hQ, smul_add, smul_sub, smul_smul]
    module
  have h1 : T * (S - D * U * D) = (a * (2 - a)) • (1 : R) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hTD, ← hTS, neg_mul, neg_mul, mul_assoc D S U, hSU,
      mul_one]
    abel
  have h2 : (S - D * U * D) * T = (a * (2 - a)) • (1 : R) := by
    rw [sub_mul, mul_assoc, hDT, ← hST, mul_neg, mul_assoc D U, ← mul_assoc U S D, hUS,
      one_mul]
    abel
  refine ⟨⟨T, (a * (2 - a))⁻¹ • (S - D * U * D), ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (P Q : H →L[ℂ] H) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (lam : ℝ) (h0 : 0 < lam) (h2 : lam < 2) (hlam : (lam : ℂ) ∈ spectrum ℂ (P + Q)) :
    ((2 - lam : ℝ) : ℂ) ∈ spectrum ℂ (P + Q) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam ⊢
  intro h
  apply hlam
  refine w14_QBehNSA_lemma_S1_aux P Q hP.isIdempotentElem hQ.isIdempotentElem (lam : ℂ)
    ((2 - lam : ℝ) : ℂ) (by push_cast; ring) ?_ h
  have : lam * (2 - lam) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  exact_mod_cast this
