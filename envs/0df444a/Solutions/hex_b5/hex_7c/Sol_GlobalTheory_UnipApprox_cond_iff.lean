-- Prove2me | solution 1 for GlobalTheory.UnipApprox.cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:02.482373+00:00
-- url     : https://prove2.me/submissions/116a4c68-35e5-4992-b069-f14a41bf691f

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
theorem _root_.solution (e g : MA I) : Cond (adjA I) e g ↔
    (∀ v, Cond (adjV I v) (e.1 v) (g.1 v)) ∧ Cond (adjF I) e.2 g.2 :=
  ⟨fun h => ⟨fun v => ⟨congrFun (congrArg Prod.fst h.1) v, congrFun (congrArg Prod.fst h.2.1) v,
      congrFun (congrArg Prod.fst h.2.2) v⟩,
      congrArg Prod.snd h.1, congrArg Prod.snd h.2.1, congrArg Prod.snd h.2.2⟩,
    fun h => ⟨Prod.ext (funext fun v => (h.1 v).1) h.2.1, Prod.ext (funext fun v => (h.1 v).2.1) h.2.2.1,
      Prod.ext (funext fun v => (h.1 v).2.2) h.2.2.2⟩⟩
end GlobalTheory.UnipApprox
