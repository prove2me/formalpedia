-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMat_kRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:01:25.814231+00:00
-- url     : https://prove2.me/submissions/707c3e31-31c5-40b3-aa2b-e4a7f4421848

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_0d.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_lfMatFull_kRel
import Theorems.hex_62.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : Formalism.REAL.KRel ε (lfMat ε) := by
  intro a b c d hab hcd
  ext T S
  have h := congrFun (congrFun (lfMatFull_kRel ε a b c d hab hcd) T.1) S.1
  simp only [Matrix.sub_apply, lfMat_mul_apply] at h ⊢
  split_ifs at h ⊢ <;> simpa only [lfMat, Matrix.submatrix_apply, Matrix.zero_apply] using h
end ReciprocityTheory.ChartRestriction.DS
