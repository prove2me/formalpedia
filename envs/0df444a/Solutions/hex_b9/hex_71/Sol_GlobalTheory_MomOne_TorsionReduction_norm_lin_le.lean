-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.norm_lin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:49:02.061664+00:00
-- url     : https://prove2.me/submissions/d220cc62-a9b5-4c38-a0c4-d47dd5952840

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_fd.hex_c6.Thm_GlobalTheory_MomOne_TorsionReduction_norm_mul_le_of_mem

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {a c x : K} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hx : 1 < ‖x‖) :
    ‖a * x + c‖ ≤ ‖x‖ := by
  refine (norm_add_le_max _ _).trans (max_le ?_ (by linarith))
  rw [mul_comm]
  exact norm_mul_le_of_mem ha
end GlobalTheory.MomOne.TorsionReduction
