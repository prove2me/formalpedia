-- Prove2me | solution 1 for GlobalTheory.PZ.LTExist.finrank_inf_maximalUnramifiedExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:08:01.498275+00:00
-- url     : https://prove2.me/submissions/e9ec6483-49b9-4f70-a0e0-13987fbf2f54

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Theorems.hex_5b.hex_85.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_fixingSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.PZ.LTExist
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [IsGalois K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    Module.finrank K ↥(L ⊓ maximalUnramifiedExtension K Ω) = residueDegree K L := by
  set H : Subgroup (Ω ≃ₐ[K] Ω) := L.fixingSubgroup ⊔ (maximalUnramifiedExtension K Ω).fixingSubgroup with hH
  have hopen : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono le_sup_left L.fixingSubgroup_isOpen
  have hfix : IntermediateField.fixedField H = L ⊓ maximalUnramifiedExtension K Ω := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · conv_rhs => rw [← InfiniteGalois.fixedField_fixingSubgroup L]
        exact IntermediateField.fixedField_le le_sup_left
      · conv_rhs => rw [← InfiniteGalois.fixedField_fixingSubgroup (maximalUnramifiedExtension K Ω)]
        exact IntermediateField.fixedField_le le_sup_right
    · rw [IntermediateField.le_iff_le]
      exact sup_le (IntermediateField.fixingSubgroup_antitone inf_le_left)
        (IntermediateField.fixingSubgroup_antitone inf_le_right)
  have h2 : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, ← hfix, h2, hH, ← ker_unramifiedDegree,
    ← Subgroup.comap_map_eq, Subgroup.index_comap_of_surjective _ unramifiedDegree_surjective]
  exact inertiaDegree_unramifiedDegree_fixingSubgroup L
end GlobalTheory.PZ.LTExist
