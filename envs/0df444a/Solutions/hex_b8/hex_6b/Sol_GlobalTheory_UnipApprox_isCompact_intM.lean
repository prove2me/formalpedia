-- Prove2me | solution 1 for GlobalTheory.UnipApprox.isCompact_intM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:18.007887+00:00
-- url     : https://prove2.me/submissions/e0a1d9c7-7336-4e04-84a3-4f1c45237fac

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
theorem _root_.solution (hc : IsCompact (IntAf I.F I.E : Set (Bf I))) : IsCompact (intM I) := by
  have : intM I = Set.pi Set.univ fun _ : Fin I.n => Set.pi Set.univ fun _ : Fin I.n =>
      (IntAf I.F I.E : Set (Bf I)) :=
    Set.ext fun m => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ : Fin I.n => isCompact_univ_pi fun _ : Fin I.n => hc
end GlobalTheory.UnipApprox
