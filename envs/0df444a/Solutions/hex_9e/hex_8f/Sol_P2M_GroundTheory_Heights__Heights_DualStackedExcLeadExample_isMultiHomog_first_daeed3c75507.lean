-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_isMultiHomog_first_daeed3c75507
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:23.531848+00:00
-- url     : https://prove2.me/submissions/bb3bafe3-c5f2-4d7f-8580-1357aba164cd

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
theorem _root_.solution {T : Type} [Fintype T] (t : T) :
    IsMultiHomog (graphFirst t : MRing (stackedBlocks T)) (bidegree 1 0) := by
  classical
  intro m hm κ
  rw [graphFirst, support_X, Finset.mem_singleton] at hm
  subst hm
  rcases κ with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have key : ∀ s : T, ((⟨Sum.inl (), t⟩ : Σ κ, stackedBlocks T κ) = ⟨Sum.inl (), s⟩ ↔ t = s) :=
      fun s => ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
    simp [bidegree, Finsupp.single_apply, key]
    exact Finset.mem_univ _
  · have key : ∀ s : T, (⟨Sum.inl (), t⟩ : Σ κ, stackedBlocks T κ) ≠ ⟨Sum.inr (), s⟩ :=
      fun s h => by cases h
    simp [bidegree, key]
end GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
