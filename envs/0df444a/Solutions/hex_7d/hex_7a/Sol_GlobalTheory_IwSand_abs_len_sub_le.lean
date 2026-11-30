-- Prove2me | solution 1 for GlobalTheory.IwSand.abs_len_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:44:23.42087+00:00
-- url     : https://prove2.me/submissions/e05b469d-ea33-4fc7-9c0c-bfd306272ab6

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_2d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaProductGaugeSandwichNearOne
import Theorems.hex_23.hex_de.Thm_GlobalTheory_IwConst_len_add_le
import Theorems.hex_81.hex_ab.Thm_GlobalTheory_IwConst_len_neg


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
theorem _root_.solution {d : ℕ} (x y : Fin d → ℝ) : |len x - len y| ≤ len (x - y) := by
  have h1 : len x ≤ len y + len (x - y) := by
    have h := len_add_le y (x - y)
    rwa [add_sub_cancel] at h
  have h2 : len y ≤ len x + len (y - x) := by
    have h := len_add_le x (y - x)
    rwa [add_sub_cancel] at h
  have h3 : len (y - x) = len (x - y) := by rw [← neg_sub, len_neg]
  rw [abs_sub_le_iff]
  constructor <;> linarith
end GlobalTheory.IwSand
