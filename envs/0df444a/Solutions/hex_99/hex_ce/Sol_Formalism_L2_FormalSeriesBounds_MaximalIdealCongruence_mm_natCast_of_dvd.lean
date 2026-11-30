-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_natCast_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:23.009771+00:00
-- url     : https://prove2.me/submissions/60dea8a6-df9d-4221-8bd8-01c645af518f

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_99.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_l_mul
import Theorems.hex_2a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ge_natCast
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast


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
theorem _root_.solution {n : ℕ} (h : V.l ∣ n) : V.MM (n : C) := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact mm_l_mul (ge_natCast k)
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
