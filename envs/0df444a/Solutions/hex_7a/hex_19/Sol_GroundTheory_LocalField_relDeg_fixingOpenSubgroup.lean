-- Prove2me | solution 1 for GroundTheory.LocalField.relDeg_fixingOpenSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:31:43.962598+00:00
-- url     : https://prove2.me/submissions/33389d69-86da-4b49-aaa1-3fdc4a76f2ac

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_25.hex_91.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_relDeg_eq_iff
import Theorems.hex_5b.hex_85.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_fixingSubgroup
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_04.hex_e6.Thm_GroundTheory_LocalField_unramifiedDegree_fixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (E : IntermediateField K Ω) [FiniteDimensional K E]
namespace GroundTheory.LocalField
theorem _root_.solution
    (σ : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) σ =
      unramifiedDegree E Ω (fixingSubgroupHomeomorph E σ) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have hi : inertiaDegree (unramifiedDegree K Ω)
      ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) = residueDegree K E :=
    inertiaDegree_unramifiedDegree_fixingSubgroup E
  rw [ClassFieldData.relDeg_eq_iff, localClassFieldData_deg, hi]
  exact unramifiedDegree_fixingSubgroup E σ
end GroundTheory.LocalField
