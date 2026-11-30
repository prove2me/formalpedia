-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:36:13.636696+00:00
-- url     : https://prove2.me/submissions/67cd4dfd-4bcf-4d6b-aed7-38ad64651244

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm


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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.ptRad ξ ≤ T.extNorm ρ0 ρ (T.ξExt ξ ρ0) := by
  rw [ξExt, extNorm_coe]
  show T.ptRad ξ ≤ gaussNorm (T.coeffB (algebraMap Γ T.B ξ)) ρ
  rw [coeffB_algebraMap]
  have := (T.convergesAt_of_mem_int ξ.2 ρ.2.1 (lt_of_le_of_lt ρ.2.2 ρ0.2.2)).le_gaussNorm 0
  have h0 : T.zcoeff (ξ : Γ) 0 = T.coeff (ξ : Γ) 0 := T.zcoeff_natCast _ 0
  rw [zpow_zero, mul_one, h0] at this
  exact this
end GroundTheory.PAdicHodge.TeichLift
