-- Prove2me | solution 3 for ReciprocityTheory.AnForm.A.hypIncl_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:59.977348+00:00
-- url     : https://prove2.me/submissions/57e426a9-62c3-4e7e-8675-6e3ee298ddec

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory
open scoped ContDiff
noncomputable section
theorem solution {n : ℕ} (w : Fin n → ℂ) : hypIncl w 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
