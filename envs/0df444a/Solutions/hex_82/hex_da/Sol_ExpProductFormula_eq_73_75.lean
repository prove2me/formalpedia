-- Prove2me | solution 1 for ExpProductFormula.eq_73_75
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:56.87743+00:00
-- url     : https://prove2.me/submissions/84f6cbaa-dd42-4663-8766-da2702cfe975

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace ExpProductFormula

theorem solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B C : 𝔸) :
    HasFDerivAt (fun X : 𝔸 => X ^ 2) ((2 : ℝ) • lmul ℝ A - ad ℝ A) A ∧
    (∀ x : ℝ,
      ((2 : ℝ) • lmul ℝ (x • B + x ^ 2 • C) - ad ℝ (x • B + x ^ 2 • C)) (B + (2 * x) • C) =
        (2 * x) • B ^ 2 + (3 * x ^ 2) • (B * C) + (3 * x ^ 2) • (C * B) + (4 * x ^ 3) • C ^ 2) ∧
    ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y • B + y ^ 2 • C) ^ 2)
      ((2 * x) • B ^ 2 + (3 * x ^ 2) • (B * C) + (3 * x ^ 2) • (C * B) + (4 * x ^ 3) • C ^ 2) x := by
  have action (P D : 𝔸) : ((2 : ℝ) • lmul ℝ P - ad ℝ P) D = P * D + D * P := by
    change (2 : ℝ) • (P * D) - (P * D - D * P) = _
    rw [two_smul]
    abel
  have square (P : 𝔸) : HasFDerivAt (fun X : 𝔸 => X ^ 2) ((2 : ℝ) • lmul ℝ P - ad ℝ P) P := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) P
    simp only [pow_two]
    convert! hi.mul' hi using 1
    ext D
    exact action P D
  have expand (x : ℝ) :
      ((2 : ℝ) • lmul ℝ (x • B + x ^ 2 • C) - ad ℝ (x • B + x ^ 2 • C)) (B + (2 * x) • C) =
        (2 * x) • B ^ 2 + (3 * x ^ 2) • (B * C) + (3 * x ^ 2) • (C * B) + (4 * x ^ 3) • C ^ 2 := by
    rw [action]
    simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  refine ⟨square A, expand, ?_⟩
  intro x
  have curve : HasDerivAt (fun y : ℝ => y • B + y ^ 2 • C) (B + (2 * x) • C) x := by
    simpa using! ((hasDerivAt_id' x).smul_const B).add ((hasDerivAt_pow 2 x).smul_const C)
  rw [← expand x]
  exact (square (x • B + x ^ 2 • C)).comp_hasDerivAt x curve
