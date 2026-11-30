-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:00:21.344996+00:00
-- url     : https://prove2.me/submissions/bd5fb7fe-eded-4b36-b1e2-93af29c4502b

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge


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
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution {a b : C} (ha : V.Ge 0 a) (hb : V.MM b) : V.MM (a * b) := by
  rw [mul_comm]
  exact mm_mul_ge hb ha
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
