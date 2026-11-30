-- Prove2me | solution 1 for GlobalTheory.ShapeRows.ent_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:23.271059+00:00
-- url     : https://prove2.me/submissions/2e945159-d04b-46a0-89f7-c8e5e835d99e

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BTLeFiveQuarters
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WPlPos
import Definitions.hex_25.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExcessMemIcc
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRangeSplit
import Definitions.hex_f0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoWLeFirstRow
import Definitions.hex_98.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuDCardLeASq
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankTwoLogbFiveSqLe
import Definitions.hex_47.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XLeA
import Definitions.hex_47.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleOneLtA
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlLeParams
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLe
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeRows
namespace GlobalTheory.ShapeRows
theorem _root_.solution {D : D7} (E : OrbitPlaces.Ent D) (u : D.what₂.Word) (j : ℕ) (hj : j < D.R.m) (z : Bool × HH D) :
    E.nu u j z = nuD D u j z := by
  apply YoungDiagram.ext
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  have h : (E.nu u j z).rowLen r = (nuD D u j z).rowLen r := by
    have h1 := E.nu_row u j hj z r
    have h2 := nuRowOK D u j hj z r
    exact_mod_cast h1.trans h2.symm
  rw [h]
end GlobalTheory.ShapeRows
