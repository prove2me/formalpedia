-- Prove2me | solution 1 for GroundTheory.LocalField.continuous_restrictAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:27.774776+00:00
-- url     : https://prove2.me/submissions/17897563-d7b9-4c5a-8b6a-dabaa2d3129c

import Mathlib
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {E F : IntermediateField K Ω} (h : F ≤ E) [Normal K F] :
    Continuous (restrictAut h) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E', hE', hE's⟩ := (krullTopology_mem_nhds_one_iff K F s).mp hs
  let E'' : IntermediateField K E := E'.map (IntermediateField.inclusion h)
  have : FiniteDimensional K E'' := (E'.equivMap (IntermediateField.inclusion h)).toLinearEquiv.finiteDimensional
  refine Filter.mem_map.mpr (mem_of_superset (E''.fixingSubgroup_isOpen.mem_nhds (one_mem _))
    fun σ hσ => hE's ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro y hy
  apply Subtype.ext
  rw [restrictAut_apply]
  exact congrArg Subtype.val (hσ ⟨y, h y.2⟩ (by rw [IntermediateField.mem_map]; exact ⟨y, hy, rfl⟩))
end GroundTheory.LocalField
