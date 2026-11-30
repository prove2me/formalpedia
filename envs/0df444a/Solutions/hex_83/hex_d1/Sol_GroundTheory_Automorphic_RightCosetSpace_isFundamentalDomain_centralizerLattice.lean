-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_centralizerLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:19:53.074893+00:00
-- url     : https://prove2.me/submissions/1a99dcc8-3cad-4d05-874d-70981d8c2048

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
omit [LocallyCompactSpace G] [T2Space G]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (γ : G) (ν : Measure (Subgroup.centralizer {γ}))
    (x : G) : IsFundamentalDomain (centralizerLattice Γ γ)
      {h : Subgroup.centralizer {γ} | (h : G) * x ∈ fundamentalDomain (centralizerIn Γ γ)} ν := by
  refine IsFundamentalDomain.mk' ((measurableSet_fundamentalDomain _).preimage
    ((continuous_subtype_val.mul continuous_const).measurable)).nullMeasurableSet fun h => ?_
  obtain ⟨η, hη, hηu⟩ := existsUnique_smul_mem_fundamentalDomain (centralizerIn Γ γ) ((h : G) * x)
  have hηZ : (η : G) ∈ Subgroup.centralizer {γ} := centralizerIn_le_centralizer Γ γ η.2
  have hηΓ : (⟨η, hηZ⟩ : Subgroup.centralizer {γ}) ∈ centralizerLattice Γ γ :=
    centralizerIn_le Γ γ η.2
  refine ⟨⟨⟨η, hηZ⟩, hηΓ⟩, ?_, ?_⟩
  · change (η : G) * (h : G) * x ∈ fundamentalDomain (centralizerIn Γ γ)
    rw [mul_assoc]
    exact hη
  · rintro ⟨⟨l, hlZ⟩, hlΓ⟩ hl
    change l * (h : G) * x ∈ fundamentalDomain (centralizerIn Γ γ) at hl
    have hlC : l ∈ centralizerIn Γ γ := Subgroup.mem_inf.2 ⟨hlΓ, hlZ⟩
    have := hηu ⟨l, hlC⟩ (by
      change l * ((h : G) * x) ∈ fundamentalDomain (centralizerIn Γ γ)
      rw [← mul_assoc]; exact hl)
    have hl' : l = η := congrArg Subtype.val this
    subst hl'
    rfl
end GroundTheory.Automorphic.RightCosetSpace
