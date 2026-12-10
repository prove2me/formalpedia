-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:42.258631+00:00
-- url     : https://prove2.me/submissions/8f5353c5-284b-4315-8633-17c795852328

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace
open ExactEmbezzlement

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : H) (hψ : ‖ψ‖ = 1)
    (A : Fin d → H →L[ℂ] H) (hle : (1 - ∑ i, star (A i) * A i).IsPositive)
    (hval : ∀ i, marginal ψ (star (A i) * A i) = ((φ.α i ^ 2 : ℝ) : ℂ)) :
    (∑ i, star (A i) * A i) ψ = ψ := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hle)
  have hv : ∀ i, ⟪ψ, (star (A i)) (A i ψ)⟫_ℂ = ((φ.α i ^ 2 : ℝ) : ℂ) := hval
  have h0 : ⟪ψ, (star b * b) ψ⟫_ℂ = 0 := by
    rw [← hb]
    simp [hv, inner_self_eq_norm_sq_to_K, hψ]
    norm_cast
    simp [φ.sum_sq]
  have hbψ : b ψ = 0 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] using h0
  have : (1 - ∑ i, star (A i) * A i) ψ = 0 := by simp [hb, hbψ]
  exact (by simpa [sub_eq_zero] using this : ψ = _).symm
