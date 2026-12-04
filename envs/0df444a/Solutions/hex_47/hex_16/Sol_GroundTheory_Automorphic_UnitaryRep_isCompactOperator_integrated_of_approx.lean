-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryRep.isCompactOperator_integrated_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:20.218478+00:00
-- url     : https://prove2.me/submissions/c07be0f4-5738-4f41-afb1-b53ab3bc195f

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Theorems.hex_e2.hex_e5.Thm_GroundTheory_Automorphic_UnitaryRep_dist_integrated_ccToL1_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace GroundTheory.Automorphic.UnitaryRep
theorem _root_.solution (π : UnitaryRep G H) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν]
    (h : ∀ (f : CompactlySupportedContinuousMap G ℂ) (ε : ℝ), 0 < ε →
      ∃ f' : CompactlySupportedContinuousMap G ℂ,
        IsCompactOperator (π.integrated ν (UnitaryRep.ccToL1 ν f')) ∧ ∫ x, ‖f x - f' x‖ ∂ν ≤ ε)
    (f : CompactlySupportedContinuousMap G ℂ) :
    IsCompactOperator (π.integrated ν (UnitaryRep.ccToL1 ν f)) := by
  have hcl := isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (M₁ := H) (M₂ := H)
  have hmem : π.integrated ν (UnitaryRep.ccToL1 ν f) ∈
      closure {T : H →L[ℂ] H | IsCompactOperator T} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨f', hc, hf'⟩ := h f (ε / 2) (half_pos hε)
    exact ⟨_, hc, (π.dist_integrated_ccToL1_le ν f f').trans_lt
      (hf'.trans_lt (half_lt_self hε))⟩
  exact hcl.closure_subset hmem
end GroundTheory.Automorphic.UnitaryRep
