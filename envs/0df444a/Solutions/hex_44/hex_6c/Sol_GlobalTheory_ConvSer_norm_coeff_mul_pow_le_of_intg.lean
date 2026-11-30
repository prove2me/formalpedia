-- Prove2me | solution 1 for GlobalTheory.ConvSer.norm_coeff_mul_pow_le_of_intg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:37.99087+00:00
-- url     : https://prove2.me/submissions/5478ee9c-b413-4491-86b6-d32579c3813a

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZerosStatement
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPoints
import Theorems.hex_4b.hex_9e.Thm_GlobalTheory_ConvSer_intg_iff_coeff_one_var

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer Filter Topology
open GlobalTheory GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer
theorem _root_.solution {K : Type} [NormedField K] {f : PowerSeries K}
    (hf : Intg f) (x : K) (k : ℕ) : ‖PowerSeries.coeff k f * x ^ k‖ ≤ ‖x‖ ^ k := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ((intg_iff_coeff_one_var f).1 hf k)
end GlobalTheory.ConvSer
