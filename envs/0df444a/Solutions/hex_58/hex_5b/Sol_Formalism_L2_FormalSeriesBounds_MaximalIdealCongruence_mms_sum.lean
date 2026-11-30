-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:47:36.603992+00:00
-- url     : https://prove2.me/submissions/21edd0a0-2b2c-4217-8bcc-5530c60b2517

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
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
theorem _root_.solution {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ C} (hf : ∀ i ∈ s, MMS V (f i)) :
    MMS V (∑ i ∈ s, f i) := by
  intro μ
  rw [map_sum]
  exact mm_sum s _ (fun i hi => hf i hi μ)
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
