-- Prove2me | solution 2 for GlobalTheory.FrechetOpenMapping.schwartz_exists_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:50:26.475108+00:00
-- url     : https://prove2.me/submissions/9c5147b2-a338-48fb-9ef7-d429a19fe223

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
import Theorems.hex_cf.hex_4c.Thm_GlobalTheory_FrechetOpenMapping_exists_inverse
import Theorems.hex_bd.hex_32.Thm_GlobalTheory_FrechetOpenMapping_baireSpace_of_complete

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
theorem _root_.solution : ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : SchwartzMap V ℂ →L[ℂ] SchwartzMap W ℂ),
    Function.Bijective T → ∃ S : SchwartzMap W ℂ →L[ℂ] SchwartzMap V ℂ, ∀ f, T (S f) = f := by
  intro V W _ _ _ _ T hT
  haveI : BaireSpace (SchwartzMap W ℂ) := baireSpace_of_complete _
  exact exists_inverse T hT
end GlobalTheory.FrechetOpenMapping
