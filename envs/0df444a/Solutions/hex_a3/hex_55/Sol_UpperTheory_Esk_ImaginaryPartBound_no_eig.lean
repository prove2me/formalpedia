-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.no_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:30:35.552403+00:00
-- url     : https://prove2.me/submissions/67f6f490-5245-406c-aaee-1b4e62b4bae8

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution {F : Type} [Field F] {I : Type} (σ : I → F →+* ℝ) (v : I) (γ : GL (Fin 2) F)
    (h : σ v γ.val.trace ^ 2 < 4 * σ v γ.val.det) (s : Fin 2 → F) (hs : s ≠ 0) (c : F) : s ᵥ* γ.val ≠ c • s := by
  intro heq
  set M := γ.val with hM
  have h0 : s 0 * M 0 0 + s 1 * M 1 0 = c * s 0 := by
    have := congrFun heq 0
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have h1 : s 0 * M 0 1 + s 1 * M 1 1 = c * s 1 := by
    have := congrFun heq 1
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have hp : c ^ 2 - (M 0 0 + M 1 1) * c + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
    have hs' : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hs (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
    rcases hs' with h' | h'
    · have : s 0 * (c ^ 2 - (M 0 0 + M 1 1) * c + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) = 0 := by
        linear_combination (M 1 1 - c) * h0 - M 1 0 * h1
      exact (mul_eq_zero.mp this).resolve_left h'
    · have : s 1 * (c ^ 2 - (M 0 0 + M 1 1) * c + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) = 0 := by
        linear_combination (M 0 0 - c) * h1 - M 0 1 * h0
      exact (mul_eq_zero.mp this).resolve_left h'
  have hσ := congrArg (σ v) hp
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hσ
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  simp only [map_add, map_sub, map_mul] at h
  nlinarith [sq_nonneg (2 * σ v c - (σ v (M 0 0) + σ v (M 1 1)))]
end UpperTheory.Esk.ImaginaryPartBound
