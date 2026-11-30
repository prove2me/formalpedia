-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.muCD_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:01:26.28263+00:00
-- url     : https://prove2.me/submissions/06e574c2-2f52-41b0-b5dc-e882cc808d47

import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Theorems.hex_5f.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_cPQ_pos
import Theorems.hex_0c.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_real_UJ_eq_UJ
import Theorems.hex_34.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_comap_muPolarMat_isHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : (muCD ε).IsHaarMeasure := by

  haveI hH := comap_muPolarMat_isHaar ε (Formalism.REAL.UJ ε) (real_UJ_eq_UJ ε) inferInstance inferInstance
  unfold muCD
  have hc : ENNReal.ofReal (cPQ ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (cPQ_pos ε)).ne'
  have ht : ENNReal.ofReal (cPQ ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact MeasureTheory.Measure.IsHaarMeasure.smul _ hc ht
end ReciprocityTheory.ChartRestriction.DS
