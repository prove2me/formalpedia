-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMatFull_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:50:16.168812+00:00
-- url     : https://prove2.me/submissions/26ded7bf-feab-4b6d-b1aa-2d376758c6ef

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_bf.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_fockMatrix_conjTranspose_eq_transpose
import Theorems.hex_5e.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_fockMatrix_transpose_conjTranspose
import Theorems.hex_ec.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_lfMatFull_eq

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
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (h : ε a = ε b) :
    lfMatFull ε b a = (lfMatFull ε a b)ᴴ := by
  rw [lfMatFull_eq, lfMatFull_eq]
  simp only [h]
  split_ifs <;> simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, fockMatrix_conjTranspose_eq_transpose,
    fockMatrix_transpose_conjTranspose, Matrix.conjTranspose_neg]
end ReciprocityTheory.ChartRestriction.DS
