-- Prove2me | solution 1 for Liu2026.kraus_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:44:57.404067+00:00
-- url     : https://prove2.me/submissions/9ccbcb57-bd49-47b0-868c-060f4af231ff

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem sqrt2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt2c_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq, sqrt2c]

theorem kprod (b c : Fin 2) :
    (Ekr b)ᴴ * Ekr c = Matrix.diagonal (fun a => star (vrec a b) * vrec a c) := by
  unfold Ekr
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rfl

theorem kraus_normalized_arch : ∑ b, (Ekr b)ᴴ * Ekr b = 1 := by
  simp only [kprod, Fin.sum_univ_two, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I] <;> ring_nf <;>
    norm_num [sqrt2c_sq, Complex.I_sq]

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution : ∑ b, (Ekr b)ᴴ * Ekr b = 1 := by
  apply Liu2026.kraus_normalized_arch <;> assumption
