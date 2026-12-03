-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_idx__Ext_2d3ff2ec444e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:45:53.285534+00:00
-- url     : https://prove2.me/submissions/65d92ef2-257a-4368-b2b4-9af1889b72f6

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_a6.hex_50.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_ne_zero_75aeac21a8ac
import Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe
import Theorems.hex_08.hex_6c.Thm_GroundTheory_PAdicHodge_TeichLift_idx_prim_self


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0) :
    T.lowIdx (T.ξExt ξ ρ0) (T.ptRad ξ) = 0 ∧ T.highIdx (T.ξExt ξ ρ0) (T.ptRad ξ) = 1 := by
  obtain ⟨h1, h2⟩ := T.idx_coe (b := ⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩)
    (T.ξExt_ne_zero hξ) ⟨T.ptRad_pos' hξ, hr⟩
  have e : T.coeffB ((⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩ : T.Econ ρ0) : T.B) =
      T.zcoeff (ξ : Γ) := T.coeffB_algebraMap _
  rw [e] at h1 h2
  obtain ⟨h3, h4⟩ := T.idx_prim_self hξ
  exact ⟨h1.trans h3, h2.trans h4⟩
end GroundTheory.PAdicHodge.TeichLift
