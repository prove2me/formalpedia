-- Prove2me | solution 1 for GlobalTheory.FrechetOpenMapping.baireSpace_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:48:44.930488+00:00
-- url     : https://prove2.me/submissions/c08ff0b1-56c5-4f1e-87f7-541ce82226ca

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Pointwise
open GlobalTheory
open GlobalTheory.FrechetOpenMapping
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
namespace GlobalTheory.FrechetOpenMapping
theorem _root_.solution (X : Type*) [UniformSpace X] [AddGroup X] [IsUniformAddGroup X]
    [(𝓝 (0 : X)).IsCountablyGenerated] [CompleteSpace X] : BaireSpace X := by
  haveI := IsUniformAddGroup.uniformity_countably_generated (α := X)
  letI := UniformSpace.pseudoMetricSpace X
  infer_instance
end GlobalTheory.FrechetOpenMapping
