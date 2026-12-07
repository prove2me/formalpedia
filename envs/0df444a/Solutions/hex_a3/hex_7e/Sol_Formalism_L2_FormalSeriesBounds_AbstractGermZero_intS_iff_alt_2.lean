-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.AbstractGermZero.intS_iff_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:08.475303+00:00
-- url     : https://prove2.me/submissions/6649a861-b916-495f-8641-1b1373572241

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_8a.hex_f3.Def_Formalism_LocalToGlobal_CharacterGerms_WipDworkInvG
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_ba.hex_b4.Def_Formalism_LocalToGlobal_CharacterGerms_AbstractGermZeroCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.AbstractGermZero
open Formalism.IncomingBounds
variable {C : Type} [Field C] (V : VF C)
theorem solution {σ : Type} (F : MvPowerSeries σ C) : IntS V F ↔ AltInv.IntS V.v F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
