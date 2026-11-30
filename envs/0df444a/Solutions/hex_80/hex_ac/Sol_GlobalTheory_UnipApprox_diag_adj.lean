-- Prove2me | solution 1 for GlobalTheory.UnipApprox.diag_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:01.762052+00:00
-- url     : https://prove2.me/submissions/ce490e97-f0cc-46fd-885e-b41e72431065

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_98.hex_f6.Thm_GlobalTheory_UnipApprox_map_adj
import Theorems.hex_dd.hex_5e.Thm_GlobalTheory_UnipApprox_phi_star
import Theorems.hex_25.hex_df.Thm_GlobalTheory_UnipApprox_inc_star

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
theorem _root_.solution (x) : diag I (adjE I x) = adjA I (diag I x) :=
  Prod.ext (funext fun v => map_adj _ (phi_star I v) _ _ _) (map_adj _ (inc_star I) _ _ _)
end GlobalTheory.UnipApprox
