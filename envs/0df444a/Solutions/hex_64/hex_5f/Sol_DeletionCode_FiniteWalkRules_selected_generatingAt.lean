-- Prove2me | solution 1 for DeletionCode.FiniteWalkRules.selected_generatingAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:54:58.164955+00:00
-- url     : https://prove2.me/submissions/ef80bfc6-9760-4ab6-b1eb-37461747ba3f

import Definitions.hex_2a.hex_10.Def_DeletionCode_WalkSelection
import Definitions.hex_56.hex_ca.Def_DeletionCode_FiniteGenerating
import Definitions.hex_f1.hex_77.Def_DeletionCode_CatalogueAlgebra
import Definitions.hex_f1.hex_20.Def_DeletionCode_FiniteWalkRules
import Theorems.hex_d5.hex_c4.Thm_DeletionCode_FiniteWalkRules_rational_step
import Theorems.hex_7a.hex_6e.Thm_DeletionCode_FiniteWalkRules_selectedRules_empty
import Theorems.hex_3c.hex_5f.Thm_DeletionCode_FiniteWalkRules_selectedRules_insert
import Theorems.hex_36.hex_2e.Thm_DeletionCode_FiniteWalkRules_selected_independent
import Theorems.hex_a6.hex_f8.Thm_DeletionCode_FiniteWalkRules_selectedRank_step
import Theorems.hex_10.hex_d6.Thm_DeletionCode_FiniteWalkRules_selectedRank_injOn
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_8e.hex_f0.Thm_DeletionCode_CatalogueAlgebra_rational_neg
import Theorems.hex_83.hex_83.Thm_DeletionCode_CatalogueAlgebra_rational_zero
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_neg
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_zero
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk


attribute [local simp] DeletionCode.FiniteWalkRules.rational_step
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_empty
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_insert

set_option autoImplicit true
open DeletionCode DeletionCode.FiniteWalkRules
open HeaderRecovery SignedSupport SignedRuleCount
open CatalogueAlgebra WalkSelection FiniteGenerating
variable {k m : ℕ}
namespace DeletionCode.FiniteWalkRules
theorem _root_.solution
    (p : Fin (m + 1) → Gram (windowLength k) → ℤ) (S : Finset (Fin m))
    (hind : LinearIndepOn ℚ (walkStep (rationalPath p)) (↑S : Set (Fin m)))
    (hgen : GeneratingSelected (rationalPath p) S) :
    GeneratingAt (p 0) (selectedRules p S) := by
  classical
  refine ⟨selected_independent p S hind, selectedRank p S,
    selectedRank_injOn p S hind, ?_⟩
  intro u hu g hneg
  obtain ⟨i, hi, rfl⟩ := (mem_selectedRules p S u).mp hu
  have hnegQ : walkStep (rationalPath p) i g = -1 := by
    rw [← rational_step]
    change (step p i g : ℚ) = -1
    exact_mod_cast hneg
  rcases hgen i hi g hnegQ with hbase | ⟨r, hr, hri, hrg⟩
  · left
    intro hz
    apply hbase
    simp [rationalPath, rational, hz]
  · right
    refine ⟨step p r, step_mem_selectedRules p S r hr, ?_, ?_⟩
    · simpa only [selectedRank_step p S hind r hr,
        selectedRank_step p S hind i hi] using hri
    · intro hz
      apply hrg
      rw [← rational_step]
      simp [rational, hz]
end DeletionCode.FiniteWalkRules
