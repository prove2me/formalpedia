-- Prove2me | solution 1 for OAI.SevenEighths.FiniteFourier.primitive_gaussSum_mul_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:46:08.776655+00:00
-- url     : https://prove2.me/submissions/d5183406-3e04-4323-82b8-b3b6981ff731

import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra
import Definitions.hex_52.hex_0f.Def_OAI_NumberTheory_DirichletL_FiniteFourier
import Theorems.hex_e9.hex_4a.Thm_OAI_SevenEighths_FiniteFourier_transform_inversion
import Theorems.hex_ad.hex_09.Thm_OAI_SevenEighths_FiniteFourier_transform_primitive_character

set_option autoImplicit false
open OAI
open scoped BigOperators
open OAI.SevenEighths OAI.SevenEighths.FiniteFourier
noncomputable section
variable {R : Type*} [CommRing R] [Fintype R]
namespace OAI.SevenEighths.FiniteFourier
theorem _root_.solution (χ : MulChar R ℂ)
    (hχ : IsPrimitiveOnIdeals χ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card R : ℂ) := by
  have hinv := transform_inversion ψ hψ (fun x => χ x) 1
  simp only [transform_primitive_character χ hχ, mul_one, map_one, mul_one] at hinv
  rw [star_gaussSum_eq]
  calc
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ =
        ∑ a : R, (χ⁻¹ a * gaussSum χ ψ) * ψ (-a) := by
      change gaussSum χ ψ * (∑ a : R, χ⁻¹ a * ψ⁻¹ a) = _
      rw [Finset.mul_sum]
      simp only [AddChar.inv_apply]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = (Fintype.card R : ℂ) := hinv
end OAI.SevenEighths.FiniteFourier
