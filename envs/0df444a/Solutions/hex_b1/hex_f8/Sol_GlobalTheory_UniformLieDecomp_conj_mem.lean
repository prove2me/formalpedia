-- Prove2me | solution 1 for GlobalTheory.UniformLieDecomp.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:14.27265+00:00
-- url     : https://prove2.me/submissions/be775867-b6bb-4066-be91-346ae48886db

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UniformLieDecomp
variable {n : ℕ}
namespace GlobalTheory.UniformLieDecomp
theorem _root_.solution (A B R X : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) (hB : Rᴴ * A * R = B)
    (hX : Xᴴ * A + A * X = 0) : (R⁻¹ * X * R)ᴴ * B + B * (R⁻¹ * X * R) = 0 := by
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
  have h2 : R⁻¹ᴴ * Rᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  calc _ = Rᴴ * Xᴴ * (R⁻¹ᴴ * Rᴴ) * A * R + Rᴴ * A * (R * R⁻¹) * X * R := by
        rw [← hB]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Rᴴ * (Xᴴ * A + A * X) * R := by
        rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hX]; simp
end GlobalTheory.UniformLieDecomp
