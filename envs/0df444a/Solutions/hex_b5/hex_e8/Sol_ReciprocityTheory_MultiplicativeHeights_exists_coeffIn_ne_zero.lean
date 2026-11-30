-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.exists_coeffIn_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T15:01:54.256891+00:00
-- url     : https://prove2.me/submissions/224d6607-e4f8-42bf-bd6e-1d8636bc38b8

import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
import Definitions.hex_bc.hex_99.Def_ReciprocityTheory_SemistableReduction_TorusMeanC
import Theorems.hex_b5.hex_9d.Thm_ReciprocityTheory_MultiplicativeHeights_tmSlice_coeff
import Theorems.hex_93.hex_c4.Thm_ReciprocityTheory_MultiplicativeHeights_tm_eval_update


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution (i : ι) (f : MvPolynomial ι ℂ) (hf : f ≠ 0) :
    ∃ k, coeffIn i k f ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hf
  apply MvPolynomial.funext
  intro x
  have hs : tmSlice i x f = 0 := by
    ext k
    rw [tmSlice_coeff, h k]
    simp
  rw [← update_eq_self i x, tm_eval_update, hs]
  simp
end ReciprocityTheory.MultiplicativeHeights
