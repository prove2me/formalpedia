-- Prove2me | solution 1 for Formalism.DivisionValues.weighted_log_sum_over_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:27:22.911195+00:00
-- url     : https://prove2.me/submissions/341e35f6-2e36-4b6c-8b09-c5a8e4f7c70e

import Mathlib
import Definitions.hex_2a.hex_4a.Def_Formalism_QuotientMetricDivisors_Complement2Normaliser
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Theorems.hex_1c.hex_f0.Thm_Formalism_DivisionValues_PlaceSumConjugation_plOver_finite
import Theorems.hex_8c.hex_c1.Thm_Formalism_DivisionValues_PlaceSumConjugation_lw_pos
import Theorems.hex_91.hex_1d.Thm_Formalism_DivisionValues_PlaceSumConjugation_finsum_over
import Theorems.hex_cc.hex_89.Thm_Formalism_DivisionValues_PlaceSumConjugation_vw_conj_nat
import Theorems.hex_05.hex_9b.Thm_Formalism_DivisionValues_PlaceSumConjugation_plOver_conj
import Theorems.hex_ac.hex_8f.Thm_Formalism_DivisionValues_PlaceSumConjugation_sum_lw_vw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
noncomputable section
open Formalism Formalism.DivisionValues
open PlaceSumConjugation
namespace Formalism.DivisionValues
theorem _root_.solution : LwSumOver := by
  unfold LwSumOver
  intro K _ _ _ _ g hg
  have hS := plOver_finite (K := K) g
  refine ⟨hS, fun w => vw_conj_nat g w, fun w => plOver_conj g w, fun w => lw_pos w, ?_⟩
  rw [finsum_over hS]
  exact sum_lw_vw K hg hS
end Formalism.DivisionValues
