-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fockMatrix_transpose_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:17.332087+00:00
-- url     : https://prove2.me/submissions/97f72ed9-b785-4cad-a293-bfe486389a1a

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_bf.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_fockMatrix_conjTranspose_eq_transpose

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
theorem _root_.solution (i a : Fin n) : (lfP i a)ᵀᴴ = lfP i a := by
  rw [← fockMatrix_conjTranspose_eq_transpose, Matrix.conjTranspose_conjTranspose]
end ReciprocityTheory.ChartRestriction.DS
