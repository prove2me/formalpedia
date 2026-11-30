-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:21:22.145847+00:00
-- url     : https://prove2.me/submissions/b6009942-9ea3-4ac7-a736-9437aba1ac1e

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero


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
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution : MMS V (0 : MvPowerSeries σ C) := by
  intro μ
  rw [map_zero]
  exact mm_zero
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
