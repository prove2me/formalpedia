-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.Jm_conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:52.913444+00:00
-- url     : https://prove2.me/submissions/91f0801c-9473-4b75-a647-90497f14dee2

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Theorems.hex_4c.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_eq
import Theorems.hex_4a.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_star_sg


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
theorem _root_.solution (ε : Fin n → Bool) : (Jm ε)ᴴ = Jm ε := by
  rw [Jm_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  exact star_sg ε a
end ReciprocityTheory.ChartRestriction.DS.UnitB
