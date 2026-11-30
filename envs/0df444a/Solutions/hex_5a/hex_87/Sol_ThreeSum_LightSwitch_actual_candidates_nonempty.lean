-- Prove2me | solution 1 for ThreeSum.LightSwitch.actual_candidates_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:04:00.969305+00:00
-- url     : https://prove2.me/submissions/2bd53026-66d9-43c8-a639-958bb9756bba

import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
import Definitions.hex_18.hex_74.Def_Submission_ThreeSumApsp_Lang_Lib_Logs
import Definitions.hex_73.hex_bd.Def_Submission_ThreeSum_LightSwitchBounds
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_f2.hex_4b.Thm_ThreeSum_PrimeDensity_mem_candidates
import Theorems.hex_02.hex_65.Thm_ThreeSum_Switch_actual_depth_condition
import Theorems.hex_34.hex_f9.Thm_ThreeSum_Switch_actual_residual_even
import Theorems.hex_80.hex_f1.Thm_ThreeSum_Switch_candidates_nonempty
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.Switch.mem_candidates



set_option autoImplicit false
open ThreeSum ThreeSum.LightSwitch
open Light
set_option maxHeartbeats 1800000
namespace ThreeSum.LightSwitch
theorem _root_.solution {n j : ℕ} (hj : j ≤ Switch.terminalDepth n) :
    (Switch.candidates (Scales.blockCount (Scales.inputBits n)) j
      (Switch.residualSize n j)).Nonempty := by
  by_cases hz : Switch.residualSize n j=0
  · refine ⟨0,Switch.mem_candidates.mpr ⟨by omega,?_⟩⟩
    simp [Switch.accepts,Switch.cubicNumerator,hz]
  · have hJ : 0 < Scales.blockCount (Scales.inputBits n) := by
      have hh := Switch.actual_depth_condition hj
      unfold Switch.residualSize at hz
      by_contra h
      have he : Scales.blockCount (Scales.inputBits n)=0 := by omega
      simp [he] at hz
    exact Switch.candidates_nonempty hJ (Switch.actual_depth_condition hj)
      (by omega) (Switch.actual_residual_even n j)
end ThreeSum.LightSwitch
