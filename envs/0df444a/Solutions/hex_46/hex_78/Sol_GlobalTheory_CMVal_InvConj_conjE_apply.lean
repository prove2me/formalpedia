-- Prove2me | solution 1 for GlobalTheory.CMVal.InvConj.conjE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:01:09.673475+00:00
-- url     : https://prove2.me/submissions/7ff1fbef-5899-4638-9f93-b172f11574cc

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlace
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
noncomputable section
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.InvConj
open Formalism.L2.Host Formalism.L2.Host.CT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CMVal.InvConj
theorem _root_.solution (x : E) : conjE x = IsCMField.complexConj E x := rfl
end GlobalTheory.CMVal.InvConj
