-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:26:01.996666+00:00
-- url     : https://prove2.me/submissions/f2266fb6-9cf9-4daa-b5b6-a5d90a0a4f4e

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
import Theorems.hex_b7.hex_6b.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_wim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (s : ℂ) (hs : ‖s‖ < 1) : (1 - s) ≠ 0 ∧ 0 < (Complex.I * (1 + s) / (1 - s)).im := by
  have h1 : (1 - s) ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination -h
    rw [this, norm_one] at hs
    exact lt_irrefl _ hs
  refine ⟨h1, ?_⟩
  rw [wim]
  apply div_pos
  · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg s]
  · exact Complex.normSq_pos.mpr h1
end UpperTheory.Esk.ReproducingFormulaLemmas
