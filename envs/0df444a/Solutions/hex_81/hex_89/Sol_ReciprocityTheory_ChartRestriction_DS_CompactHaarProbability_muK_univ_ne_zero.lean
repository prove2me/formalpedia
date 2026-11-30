-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.muK_univ_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:49:19.981234+00:00
-- url     : https://prove2.me/submissions/b8b449ea-618c-4cd2-a364-f89cf4b411e6

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_11.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_muK_univ_pos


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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
theorem _root_.solution (ε : Fin n → Bool) : muK ε Set.univ ≠ 0 := ((ENNReal.toReal_pos_iff.mp (muK_univ_pos ε)).1).ne'
end ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
