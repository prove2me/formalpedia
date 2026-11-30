-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_normPtExt_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:10.476179+00:00
-- url     : https://prove2.me/submissions/5ae70d08-44d8-497f-9505-df10d78f53ed

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_53.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_normU
import Theorems.hex_e9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 ρ (T.normPtExt hξ ρ0 - 1) = T.ptRad ξ / ρ := by
  rw [normPtExt, ← Completion.coe_one, ← Completion.coe_sub, extNorm_coe]
  show gaussNorm (T.coeffB (T.normPt hξ - 1)) ρ = _
  rw [normPt, add_sub_cancel_left]
  have hρ0 := rad_pos ρ0 ρ
  have hρ1 := rad_lt_one ρ0 ρ
  rw [(T.convergesAt_coeffB_mul hρ0 hρ1
    (T.algebraMap_int_mem_Econ (T.normU_mem_int hξ) ⟨ρ, hρ0, hρ1⟩)
    (T.invSelf_mem_Econ ⟨ρ, hρ0, hρ1⟩)).2, coeffB_algebraMap, T.gaussNorm_normU hξ hρ0 hρ1,
    coeffB_invSelf, gaussNorm_pi_single _ _ hρ0, norm_one, one_mul, zpow_neg, zpow_one, div_eq_mul_inv]
end GroundTheory.PAdicHodge.TeichLift
