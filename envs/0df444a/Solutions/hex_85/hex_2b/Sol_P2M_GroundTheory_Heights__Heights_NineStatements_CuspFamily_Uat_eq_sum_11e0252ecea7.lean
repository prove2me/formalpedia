-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_Uat_eq_sum_11e0252ecea7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:43:25.805192+00:00
-- url     : https://prove2.me/submissions/479cc4e3-cfbd-43a8-8a35-98f32f372af8

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
open GroundTheory.Heights₂.Heights.NineStatements.CuspFamily
variable {D : ComponentData II Ψ K ι Ω E} (F : CuspFamily D)
open Classical
namespace GroundTheory.Heights₂.Heights.NineStatements.CuspFamily
theorem _root_.solution (z : (Σ k, ι k) → ℂ) :
    F.Uat z = ∑ c, if F.comp z = c then (F.cusp c).cuspWeight z else 0 := by
  rw [Finset.sum_eq_single (F.comp z) (fun c _ hc => if_neg (Ne.symm hc)) (fun h => absurd (Finset.mem_univ _) h),
    if_pos rfl]
  rfl
end GroundTheory.Heights₂.Heights.NineStatements.CuspFamily
