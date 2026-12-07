-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.onep_KG_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:48:40.964993+00:00
-- url     : https://prove2.me/submissions/426d45ad-405c-4976-a167-6cc78ef8011b

import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} {g h : KG ε} (hgh : toMK g = toMK h) : g = h := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
