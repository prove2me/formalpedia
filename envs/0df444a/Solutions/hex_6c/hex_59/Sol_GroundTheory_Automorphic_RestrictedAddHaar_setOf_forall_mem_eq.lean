-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.setOf_forall_mem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:07.266432+00:00
-- url     : https://prove2.me/submissions/ef7dc5a7-adf6-43eb-8dd5-8cae399b36ee

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_af.hex_f7.Thm_GroundTheory_Automorphic_RestrictedAddHaar_mem_box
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
theorem _root_.solution :
    {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} =
      (box C ∅ : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C ∅ ⁻¹' univ := by
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, SetLike.mem_coe, mem_box, Finset.notMem_empty,
    not_false_eq_true, true_implies, mem_preimage, mem_univ, and_true]
end GroundTheory.Automorphic.RestrictedAddHaar
