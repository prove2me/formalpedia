-- Prove2me | solution 1 for GlobalTheory.UnipApprox.continuous_toMA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:56:58.18421+00:00
-- url     : https://prove2.me/submissions/e21dc9fd-ec5d-4922-9b8b-895e0424ead5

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
variable [TopologicalSpace (Bf I)] [IsTopologicalRing (Bf I)]
omit [IsTopologicalRing (Bf I)]
namespace GlobalTheory.UnipApprox
theorem _root_.solution (hind : IsInducing (fun x : I.Gf => (x : GL (Fin I.n) (Bf I)))) : Continuous (toMA I) :=
  (continuous_pi fun v => (continuous_const.matrix_mul (Units.continuous_val.comp
    (continuous_subtype_val.comp ((continuous_apply v).comp continuous_fst)))).matrix_mul continuous_const).prodMk
    (Units.continuous_val.comp (hind.continuous.comp continuous_snd))
end GlobalTheory.UnipApprox
