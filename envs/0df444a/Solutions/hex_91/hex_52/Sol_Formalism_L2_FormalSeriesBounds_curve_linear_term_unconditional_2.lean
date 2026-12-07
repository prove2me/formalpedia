-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.curve_linear_term_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:18:49.086347+00:00
-- url     : https://prove2.me/submissions/dcd6b533-e820-4e6c-a081-52ad7cea368c

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Theorems.hex_8e.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_curve_coefficient_linear_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : CurveLinearTermCondition := by
  intro C _ _ V O _ _ dd Y γ U hγ hL v hv
  exact ZeroAxisEmbedding.curve_coefficient_linear_term Y hγ hL v hv
end Formalism.L2.FormalSeriesBounds
