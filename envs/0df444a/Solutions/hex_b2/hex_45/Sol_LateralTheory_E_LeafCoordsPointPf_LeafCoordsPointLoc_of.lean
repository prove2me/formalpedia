-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointPf.LeafCoordsPointLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:42.877447+00:00
-- url     : https://prove2.me/submissions/e473e6e3-c1a4-4ba2-a5a9-a7d0285c3960

import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfDefectZero
import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Theorems.hex_f2.hex_5c.Thm_LateralTheory_E_LeafCoordsPointPf_exists_smul_mem_of_span
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_08.hex_ed.Thm_LateralTheory_E_LeafCoordsPf_ideal_fg
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise TensorProduct
namespace LateralTheory.E.LeafCoordsPointPf
theorem _root_.solution (hR : LeafCoordsPointRes) : LeafCoordsPointLoc := by
  intro d e A B _ _ _ I hB hBI P hP hIP
  obtain ⟨t, y, hI, hΩ⟩ := hR d e A B I hB hBI P hIP
  have hfg := ideal_fg I _ _ hB hBI
  have : Module.Finite B I := Module.Finite.iff_fg.mpr hfg
  have := hB.isStandardSmooth
  refine ⟨fun j => t j, y, fun j => (t j).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hsm⟩ := exists_smul_mem_of_span P t hI ⟨x, hx⟩
    refine ⟨s, hs, Submodule.mem_sup_left ?_⟩
    have := Submodule.mem_map_of_mem (f := I.subtype) hsm
    rw [Submodule.map_span, ← Set.range_comp] at this
    simpa [Function.comp_def] using this
  · intro ω
    obtain ⟨s, hs, hsm⟩ := exists_smul_mem_of_span P _ hΩ ω
    exact ⟨s, hs, Submodule.mem_sup_left hsm⟩
end LateralTheory.E.LeafCoordsPointPf
