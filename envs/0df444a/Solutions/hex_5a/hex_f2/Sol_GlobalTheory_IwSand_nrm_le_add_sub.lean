-- Prove2me | solution 1 for GlobalTheory.IwSand.nrm_le_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:31:00.328304+00:00
-- url     : https://prove2.me/submissions/ffecf33b-addf-48e7-8ec6-e66abfff249e

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_2d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaProductGaugeSandwichNearOne
import Theorems.hex_0a.hex_0c.Thm_GlobalTheory_IwConst_nrm_add_le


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
theorem _root_.solution (X Y : Matrix (Fin n) (Fin n) ℂ) : nrm X ≤ nrm Y + nrm (X - Y) := by
  have h := nrm_add_le Y (X - Y)
  rwa [add_sub_cancel] at h
end GlobalTheory.IwSand
