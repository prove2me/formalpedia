-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.measure_setOf_forall_mem_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:12.440727+00:00
-- url     : https://prove2.me/submissions/e28d42b6-9101-4675-b34c-b1e5bad86779

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_af.hex_f7.Thm_GroundTheory_Automorphic_RestrictedAddHaar_mem_box
import Theorems.hex_0a.hex_55.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isOpen_box
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box
import Theorems.hex_77.hex_1f.Thm_GroundTheory_Automorphic_RestrictedHaar_mem_box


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
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (μ : Measure (Πʳ i, [G i, (C i : Set (G i))])) [μ.IsAddHaarMeasure] :
    0 < μ {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} := by
  have h : {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} =
      (box C ∅ : Set (Πʳ i, [G i, (C i : Set (G i))])) := by
    ext x
    simp [mem_box]
  rw [h]
  exact (isOpen_box C hCo ∅).measure_pos μ ⟨0, (box C ∅).zero_mem⟩
end GroundTheory.Automorphic.RestrictedAddHaar
