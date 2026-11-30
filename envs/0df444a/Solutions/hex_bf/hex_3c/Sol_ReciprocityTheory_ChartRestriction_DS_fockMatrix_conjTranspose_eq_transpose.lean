-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fockMatrix_conjTranspose_eq_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:48.929304+00:00
-- url     : https://prove2.me/submissions/f65e3897-fa31-41a4-b3c1-a19feff02b32

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_7d.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_lf_repr_cp_star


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
theorem _root_.solution (i a : Fin n) : (lfP i a)ᴴ = (lfP i a)ᵀ := by
  ext T S
  simp only [conjTranspose_apply, transpose_apply, lfP, LinearMap.toMatrix_apply]
  exact lf_repr_cp_star (i, a) T S
end ReciprocityTheory.ChartRestriction.DS
