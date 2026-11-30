-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_mul_Jm__593d0313e35c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:17.40808+00:00
-- url     : https://prove2.me/submissions/82c9ade7-b230-486c-bc62-2b1be75ddd7a

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Theorems.hex_4c.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_eq
import Theorems.hex_dd.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_sg_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution (ε : Fin n → Bool) : Jm ε * Jm ε = 1 := by
  rw [Jm_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  exact sg_mul_self ε a
end ReciprocityTheory.ChartRestriction.DS.UnitB
