-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:42.657846+00:00
-- url     : https://prove2.me/submissions/98b59e8f-8d65-47d2-88d7-7bcc6ac319dc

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
theorem _root_.solution : ∃ ρ v, IsNzFamily planeLine ρ v := by
  refine ⟨1, ![(1, 0)], le_rfl, fun a => by fin_cases a; exact mem_planeLine.2 rfl, ?_, ?_⟩
  · rw [linearIndependent_unique_iff]; simp
  · have : Submodule.span GaussianInt (Set.range ![((1, 0) : GaussianInt × GaussianInt)]) = planeLine := by
      simp [planeLine]
    rw [this, AddSubgroup.relIndex_self]
    exact one_ne_zero
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
