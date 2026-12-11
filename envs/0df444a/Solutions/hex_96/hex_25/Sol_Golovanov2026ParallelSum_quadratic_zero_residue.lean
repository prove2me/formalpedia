-- Prove2me | solution 1 for Golovanov2026ParallelSum.quadratic_zero_residue
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:15:58.726691+00:00
-- url     : https://prove2.me/submissions/5eabeb67-027b-45e8-a752-653d161d2ec3

import Mathlib

set_option linter.unusedSimpArgs false in
theorem solution {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (na nc β : A)
    (h1 : (na + nc) * β = 1) (h2 : β * (na + nc) = 1) (hν : na * β * nc = 0)
    (hsq : na ^ 2 = nc ^ 2) (ε : 𝕜) (hε : ε ≠ 0) :
    na ^ 2 = 0 ∧ nc ^ 2 = 0 ∧
      (na + algebraMap 𝕜 A ε) * β * (nc - algebraMap 𝕜 A ε) = -(ε ^ 2) • β ∧
      (na + algebraMap 𝕜 A ε) * (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) = 1 ∧
      (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) * (na + algebraMap 𝕜 A ε) = 1 ∧
      (nc - algebraMap 𝕜 A ε) * (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) = 1 ∧
      (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) * (nc - algebraMap 𝕜 A ε) = 1 ∧
      (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) + (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) = -(ε ^ 2)⁻¹ • (na + nc) ∧
      (-(ε ^ 2) • β) * (-(ε ^ 2)⁻¹ • (na + nc)) = 1 ∧
      (-(ε ^ 2)⁻¹ • (na + nc)) * (-(ε ^ 2) • β) = 1 := by
  have e2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have he : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
  have he' : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
  have he2 : ε ^ 2 * (ε ^ 2)⁻¹ = 1 := mul_inv_cancel₀ e2
  have he2' : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ e2
  have hc : ε * (ε ^ 2)⁻¹ = ε⁻¹ := by field_simp
  have hc' : (ε ^ 2)⁻¹ * ε = ε⁻¹ := by rw [mul_comm]; exact hc
  have commute : (na + nc) * na = nc * (na + nc) := by
    rw [add_mul, mul_add, ← pow_two, ← pow_two, hsq, add_comm]
  have move : na * β = β * nc := calc
    na * β = (β * (na + nc)) * na * β := by rw [h2, one_mul]
    _ = β * ((na + nc) * na) * β := by rw [mul_assoc β]
    _ = β * nc := by rw [commute, mul_assoc β (nc * (na + nc)) β, mul_assoc nc, h1, mul_one]
  have ncz : nc * nc = 0 := calc
    nc * nc = ((na + nc) * β) * (nc * nc) := by rw [h1, one_mul]
    _ = (na + nc) * (β * nc * nc) := by simp only [mul_assoc]
    _ = 0 := by rw [← move, hν, mul_zero]
  have naz : na * na = 0 := by rw [← pow_two, hsq, pow_two, ncz]
  refine ⟨by simpa only [pow_two] using naz, by simpa only [pow_two] using ncz,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_smul, hν, ← move, zero_add,
      pow_two, neg_smul] <;> abel
  · simp only [Algebra.algebraMap_eq_smul_one, add_mul, sub_mul, mul_add, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_neg,
      smul_smul, naz, ncz, smul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_neg,
      he, he', hc, hc', neg_smul, one_smul] <;> abel
  · simp only [Algebra.algebraMap_eq_smul_one, add_mul, sub_mul, mul_add, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_neg,
      smul_smul, naz, ncz, smul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_neg,
      he, he', hc, hc', neg_smul, one_smul] <;> abel
  · simp only [Algebra.algebraMap_eq_smul_one, add_mul, sub_mul, mul_add, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_neg,
      smul_smul, naz, ncz, smul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_neg,
      he, he', hc, hc', neg_smul, one_smul] <;> abel
  · simp only [Algebra.algebraMap_eq_smul_one, add_mul, sub_mul, mul_add, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_neg,
      smul_smul, naz, ncz, smul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_neg,
      he, he', hc, hc', neg_smul, one_smul] <;> abel
  · simp only [neg_smul, smul_add]
    abel
  · simp only [smul_mul_smul_comm, neg_mul_neg, he2, h2, one_smul]
  · simp only [smul_mul_smul_comm, neg_mul_neg, he2', h1, one_smul]
