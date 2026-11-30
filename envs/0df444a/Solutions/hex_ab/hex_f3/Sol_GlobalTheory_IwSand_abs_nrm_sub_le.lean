-- Prove2me | solution 1 for GlobalTheory.IwSand.abs_nrm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:19.475205+00:00
-- url     : https://prove2.me/submissions/111a87b1-a9dc-4a82-bb93-154e209ab2d4

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_2d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaProductGaugeSandwichNearOne
import Theorems.hex_5a.hex_f2.Thm_GlobalTheory_IwSand_nrm_le_add_sub
import Theorems.hex_e4.hex_02.Thm_GlobalTheory_IwConst_nrm_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwSand
variable {n : ℕ}
namespace GlobalTheory.IwSand
theorem _root_.solution (X Y : Matrix (Fin n) (Fin n) ℂ) : |nrm X - nrm Y| ≤ nrm (X - Y) := by
  have h1 := nrm_le_add_sub X Y
  have h2 := nrm_le_add_sub Y X
  have h3 : nrm (Y - X) = nrm (X - Y) := by rw [← neg_sub, nrm_neg]
  rw [abs_sub_le_iff]
  constructor <;> linarith
end GlobalTheory.IwSand
