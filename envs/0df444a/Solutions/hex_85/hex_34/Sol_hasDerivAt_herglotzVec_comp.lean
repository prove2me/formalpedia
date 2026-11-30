-- Prove2me | solution 1 for hasDerivAt_herglotzVec_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:59.312198+00:00
-- url     : https://prove2.me/submissions/dc6aecec-ad91-489c-b77e-4e1bd1ec1796

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_25.hex_fa.Thm_circPos_mul_fourier_neg_one
public import Theorems.hex_dd.hex_f5.Thm_circPos_mul_fourier_one
public import Theorems.hex_07.hex_d5.Thm_hasFDerivAt_herglotzDir
public import Theorems.hex_13.hex_70.Thm_herglotzDir_mul_phase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) {γ : ℝ → ℂ} {γ' : ℂ} {θ : ℝ}
    (hγ : HasDerivAt γ γ' θ) :
    HasDerivAt (fun t => herglotzVec k a (γ t))
      ((-(I * k / 2)) • (γ' • shiftAdj (herglotzVec k a (γ θ)) +
        conj γ' • (shift (herglotzVec k a (γ θ)) + herglotzWave k a (γ θ) • e0))) θ := by
  have h1 : HasFDerivAt (herglotzVec k a)
      ((circPos.restrictScalars ℝ) ∘L
        (ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a (γ θ))) ∘L herglotzPhase k) (γ θ) :=
    (circPos.restrictScalars ℝ).hasFDerivAt.comp _ (hasFDerivAt_herglotzDir k a (γ θ))
  have h2 := h1.comp_hasDerivAt θ hγ
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h2
  · rfl
  · simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_restrictScalars']
    rw [herglotzDir_mul_phase, map_smul, map_add, map_smul, map_smul, circPos_mul_fourier_neg_one,
      circPos_mul_fourier_one]
    rfl
