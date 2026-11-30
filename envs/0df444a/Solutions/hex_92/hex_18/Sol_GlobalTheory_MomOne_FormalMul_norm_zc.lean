-- Prove2me | solution 1 for GlobalTheory.MomOne.FormalMul.norm_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:59:05.053739+00:00
-- url     : https://prove2.me/submissions/521e600e-cc4f-44c3-a806-11b450e79ecd

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_3e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupPadicMulIntegralVanishingOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FormalMul
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FormalMul
theorem _root_.solution (a : ℤ_[q]) : ‖zc a‖ = ‖a‖ := by
  rw [zc, norm_algebraMap']; rfl
end GlobalTheory.MomOne.FormalMul
