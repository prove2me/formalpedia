-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.fixed_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:16.257175+00:00
-- url     : https://prove2.me/submissions/0cec1c8b-7578-42ee-bbfa-38aef867b6f1

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul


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
theorem _root_.solution (g : GL (Fin 2) ℝ) (h : g.val.trace ^ 2 < 4 * g.val.det) : ∃ z : P, g • z = z := by
  have ht : g.val.trace = g 0 0 + g 1 1 := Matrix.trace_fin_two _
  have hd : g.val.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := det_eq g
  rw [ht, hd] at h
  have hc : g 1 0 ≠ 0 := by
    intro hc
    rw [hc] at h
    nlinarith [sq_nonneg (g 0 0 - g 1 1)]
  have hs0 : 0 < 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) - (g 0 0 + g 1 1) ^ 2 := by linarith
  set s := Real.sqrt (4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) - (g 0 0 + g 1 1) ^ 2) with hs_def
  have hspos : 0 < s := Real.sqrt_pos.mpr hs0
  have hs2 : s ^ 2 = 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) - (g 0 0 + g 1 1) ^ 2 := Real.sq_sqrt hs0.le
  have h2c : ((2 * g 1 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hc
  set zc : ℂ := (((g 0 0 - g 1 1 : ℝ) : ℂ) + (s : ℂ) * Complex.I) / ((2 * g 1 0 : ℝ) : ℂ) with hzc
  have him : zc.im = s / (2 * g 1 0) := by
    rw [hzc]
    rw [Complex.div_ofReal_im]; simp
  have hz : zc.im ≠ 0 := by
    rw [him]; exact div_ne_zero hspos.ne' (mul_ne_zero two_ne_zero hc)
  have hz2 : ((2 * g 1 0 : ℝ) : ℂ) * zc = ((g 0 0 - g 1 1 : ℝ) : ℂ) + (s : ℂ) * Complex.I := by
    rw [hzc, mul_comm]; exact div_mul_cancel₀ _ h2c
  push_cast at hz2
  have hs2C : (s : ℂ) ^ 2 = 4 * ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) - (g 0 0 + g 1 1) ^ 2 := by
    exact_mod_cast hs2
  have hQ : (4 * (g 1 0 : ℂ)) * ((g 1 0 : ℂ) * zc ^ 2 - ((g 0 0 : ℂ) - g 1 1) * zc - g 0 1) = 0 := by
    linear_combination (2 * (g 1 0 : ℂ) * zc + (s : ℂ) * Complex.I - ((g 0 0 : ℂ) - g 1 1)) * hz2
      + (s : ℂ) ^ 2 * Complex.I_sq - hs2C
  have h4c : (4 : ℂ) * (g 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hc)
  have hQ0 := (mul_eq_zero.mp hQ).resolve_left h4c
  let zP : P := ⟨zc, hz⟩
  refine ⟨zP, Subtype.ext ?_⟩
  change (g • zP).1 = zc
  rw [coe_smul]
  change num g zc / den g zc = zc
  rw [div_eq_iff (den_ne g hz)]
  simp only [num, den]
  linear_combination (-1 : ℂ) * hQ0
end UpperTheory.Esk.ImaginaryPartBound
