-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.proj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:36.733905+00:00
-- url     : https://prove2.me/submissions/b0c99051-08e1-45ca-99cf-11896a0a4299

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_CurvRemainder_re_form_comb
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_CurvRemainder_re_form_swap
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HermFrame_form_sub_left
import Theorems.hex_3f.hex_4a.Thm_GlobalTheory_HermFrame_form_sub_right
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {P₀ P : Matrix n n ℂ} (h₀ : P₀.IsHermitian) (h₁ : P.IsHermitian) {σ : ℝ}
    {X p q : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ p w + (σ : ℂ) * form P q w) (u : n → ℂ) :
    (1 - σ) * (form P₀ p p).re + σ * (form P q q).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re
      = (1 - σ) * (form P₀ (p - u) (p - u)).re + σ * (form P (q - u) (q - u)).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) (X - u) (X - u)).re := by
  have hh := congrArg Complex.re (h u)
  rw [re_form_comb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hh
  have s1 := re_form_swap h₀ p u
  have s2 := re_form_swap h₀ X u
  have s3 := re_form_swap h₁ q u
  have s4 := re_form_swap h₁ X u
  rw [re_form_comb, re_form_comb]
  simp only [form_sub_left, form_sub_right, Complex.sub_re]
  linear_combination (1 - σ) * s1 + σ * s3 - (1 - σ) * s2 - σ * s4 - 2 * hh
end GlobalTheory.CurvRemainder
