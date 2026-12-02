-- Prove2me | solution 1 for UpperTheory.GalN.OpenB.le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:38:10.909282+00:00
-- url     : https://prove2.me/submissions/0ed6a2ae-7d02-4119-ad9f-d96563fb7570

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory
namespace UpperTheory.GalN
namespace OpenB
theorem _root_.solution {q : ℕ} {α : ℂ} (h : OpenB q α) (hq : 1 < q) {x : ℝ} (hx : 1 / 2 ≤ x) : ‖α‖ ≤ (q : ℝ) ^ x :=
  h.2.le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le) hx)
end OpenB
end UpperTheory.GalN
