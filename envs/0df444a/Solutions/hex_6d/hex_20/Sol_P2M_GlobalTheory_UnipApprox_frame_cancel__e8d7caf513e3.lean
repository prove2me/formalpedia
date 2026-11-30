-- Prove2me | solution 1 for P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:14.163912+00:00
-- url     : https://prove2.me/submissions/227d0649-e762-4d7c-bcd8-d71d1d093a70

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
namespace GlobalTheory.UnipApprox
theorem _root_.solution (v) (m : Matrix (Fin I.n) (Fin I.n) ℂ) :
    I.P v * ((I.P v)⁻¹ * m * I.P v) * (I.P v)⁻¹ = m := by
  rw [← mul_assoc, ← mul_assoc, frame_mul_inv, one_mul, mul_assoc, frame_mul_inv, mul_one]
end GlobalTheory.UnipApprox
