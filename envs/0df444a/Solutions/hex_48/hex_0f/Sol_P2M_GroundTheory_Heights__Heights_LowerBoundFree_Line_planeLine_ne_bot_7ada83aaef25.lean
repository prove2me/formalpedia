-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_ne_bot_7ada83aaef25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:41.744701+00:00
-- url     : https://prove2.me/submissions/6737fc71-c22f-4432-ad95-321469f9300d

import Mathlib
import Definitions.hex_a8.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_EqZeroOfIsIsoSub
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Theorems.hex_e0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GaussianInt
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution : planeLine ≠ ⊥ := by
  intro h
  have : ((1, 0) : GaussianInt × GaussianInt) ∈ planeLine := mem_planeLine.2 rfl
  rw [h, Submodule.mem_bot] at this
  exact one_ne_zero (congrArg Prod.fst this)
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
