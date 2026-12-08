-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.AbstractGermZero.intS_iff_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:11.715625+00:00
-- url     : https://prove2.me/submissions/e57a7281-6fb7-4f31-a644-e6219589f6aa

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IntS; try unfold AltInv.IntS; try unfold V.v; first | tauto | simp_all | grind | aesop)
