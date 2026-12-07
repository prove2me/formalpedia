-- Prove2me | solution 2 for GlobalTheory.Fc.ClassTwoEntries.divisionSecondComplement_constructedPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:47.877927+00:00
-- url     : https://prove2.me/submissions/78010e65-972f-4bc0-b9aa-813c2e8f02e7

import Mathlib
import Definitions.hex_5c.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DivisionSecondComplementAtConstructedPoints
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_50.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConstantsClosedUnderSizeBounds
import Definitions.hex_96.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DivisionSecondComplementConstructedPoints
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_admissibleConstants_closed_under_sizeBounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.ClassTwoEntries
namespace GlobalTheory.Fc.ClassTwoEntries
theorem _root_.solution : ∀ (Bd : BdT) (Q : V4.Slot) (Lk : LkT Bd), ClassTwoEntries.DivisionSecondComplementAtConstructedPoints Q Lk := by
  intro Bd Q Lk
  exact Row0.row (Row0.of_all (Q := Q) fun 𝒜 =>
    GlobalTheory.admissibleConstants_closed_under_sizeBounds (W3 𝒜) fun _ h => ⟨h.2.2.1, h.2.2.2⟩) Lk
end GlobalTheory.Fc.ClassTwoEntries
