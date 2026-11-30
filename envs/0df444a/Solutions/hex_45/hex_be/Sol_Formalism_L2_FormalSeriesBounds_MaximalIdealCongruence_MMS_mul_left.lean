-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.MMS.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:21:19.023679+00:00
-- url     : https://prove2.me/submissions/4fdd3f0e-3e65-40c1-8cb5-8f9d0c8893a3

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum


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
namespace MMS
theorem _root_.solution {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : MMS V g) : MMS V (f * g) := by
  intro μ
  rw [MvPowerSeries.coeff_mul]
  exact mm_sum _ _ (fun p _ => mm_mul_ge' (hf p.1) (hg p.2))
end MMS
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
