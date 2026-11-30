-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.exists_finset_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:31.115816+00:00
-- url     : https://prove2.me/submissions/d32bb96b-2089-492b-bc7d-497fb325356b

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution {F : ∀ i, G i → ℂ} (hF1 : ∀ᶠ i in cofinite, ∀ c ∈ C i, F i c = 1) :
    ∃ T₀ : Finset ι, ∀ i ∉ T₀, ∀ c ∈ C i, F i c = 1 := by
  have h := Filter.eventually_cofinite.1 hF1
  refine ⟨h.toFinset, fun i hi ↦ ?_⟩
  by_contra hc
  exact hi (h.mem_toFinset.2 hc)
end GroundTheory.Automorphic.RestrictedHaar
