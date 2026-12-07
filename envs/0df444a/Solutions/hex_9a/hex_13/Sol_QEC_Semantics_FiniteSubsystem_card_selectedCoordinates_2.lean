-- Prove2me | solution 2 for QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:34.859125+00:00
-- url     : https://prove2.me/submissions/acbd82cc-0ea7-4847-b1f4-1a2cbc44822f

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
open QEC.Semantics.FiniteSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι) :
    Fintype.card S.SelectedCoordinates = S.selected.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
