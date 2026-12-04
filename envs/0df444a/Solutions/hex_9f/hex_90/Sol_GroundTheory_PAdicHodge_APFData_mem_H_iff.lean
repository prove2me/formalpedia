-- Prove2me | solution 1 for GroundTheory.PAdicHodge.APFData.mem_H_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:28.261378+00:00
-- url     : https://prove2.me/submissions/1e6b86a1-33b8-45fc-93de-52f1798e47b4

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_6e.hex_81.Thm_GroundTheory_PAdicHodge_fixingSubgroup_upperField
import Theorems.hex_45.hex_2b.Thm_GroundTheory_PAdicHodge_upperField_mono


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
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
open GroundTheory.PAdicHodge.APFData
variable (d : APFData L)
namespace GroundTheory.PAdicHodge.APFData
theorem _root_.solution (n : ℕ) (g : Gal((d.F (n + 1) : IntermediateField K Ω)/K)) :
    g ∈ d.H n ↔ ∀ z : (d.F (n + 1) : IntermediateField K Ω),
      (z : Ω) ∈ (d.F n : IntermediateField K Ω) → (g z : Ω) = z := by
  constructor
  · intro hg z hz
    have hg' : g ∈ (upperSupFixing K Ω L (d.u n)).map
        (AlgEquiv.restrictNormalHom (upperFieldFG d.apf (d.u (n + 1)) : IntermediateField K Ω)) := by
      rw [map_upperSupFixing d.apf]; exact hg
    obtain ⟨σ, hσ, rfl⟩ := hg'
    rw [← fixingSubgroup_upperField d.apf] at hσ
    exact (AlgEquiv.restrictNormalHom_apply _ σ z).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hz)
  · intro hg
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := (d.F (n + 1) : IntermediateField K Ω)) Ω g
    refine d.restrict_mem_H n ?_
    rw [← fixingSubgroup_upperField d.apf, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨z, rfl⟩ : ∃ z : (d.F (n + 1) : IntermediateField K Ω), (z : Ω) = x :=
      ⟨⟨x, upperField_mono (d.u_mono (Nat.le_succ n)) hx⟩, rfl⟩
    rw [← AlgEquiv.restrictNormalHom_apply]
    exact hg z hx
end GroundTheory.PAdicHodge.APFData
