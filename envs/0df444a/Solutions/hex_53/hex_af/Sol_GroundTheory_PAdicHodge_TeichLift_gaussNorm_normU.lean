-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_normU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:43:35.461334+00:00
-- url     : https://prove2.me/submissions/442ed04e-c19b-46df-bfa9-69396bc5e5e6

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_23.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_norm_red_vInv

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
theorem _root_.solution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    gaussNorm (T.zcoeff (T.normU hξ)) ρ = T.ptRad ξ := by
  rw [normU, T.gaussNorm_zcoeff_mul hρ0 hρ1 (T.convergesAt_teich _ ρ)
    (T.convergesAt_of_mem_int (T.vInv hξ).2 hρ0 hρ1), T.gaussNorm_teich _ hρ0,
    T.gaussNorm_eq_one_of_mem_int (T.vInv hξ).2 (T.norm_red_vInv hξ) hρ0 hρ1, mul_one]
  rfl
end GroundTheory.PAdicHodge.TeichLift
