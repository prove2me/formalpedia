-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.isSquareIntegrable_of_compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:31.445263+00:00
-- url     : https://prove2.me/submissions/7773ed54-e307-4c57-b930-962bd0af6250

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_a3.hex_2e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_apply_out
import Theorems.hex_04.hex_b2.Thm_GroundTheory_Automorphic_SchurOrthogonality_norm_coeff_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [CompactSpace (G ⧸ Z)] [IsFiniteMeasure ν]
    (hπs : IsSmooth π) (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) :
    IsSquareIntegrable Z ν π := by
  refine ⟨h1, fun v φ => ?_⟩
  have hc : Continuous fun q : G ⧸ Z => ‖(φ : Module.Dual ℂ V) (π q.out v)‖ :=
    continuous_apply_out (F := fun g => ‖(φ : Module.Dual ℂ V) (π g v)‖)
      (norm_coeff_mul_mem h1 v _) (continuous_dual_orbit (hπs v) _).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun q => hC q (mem_univ q))
end GroundTheory.Automorphic.SchurOrthogonality
