-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_liftExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:53.246156+00:00
-- url     : https://prove2.me/submissions/90103608-dbbf-4ab6-a733-e704a6d35db1

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot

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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (z : L) {V : Γ} (hV : V ∈ T.int)
    (h1 : ‖T.red V‖ = 1) (σ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 σ (T.liftExt ρ0 z hV) = ‖z‖ := by
  rw [liftExt, extNorm_coe]
  show gaussNorm (T.coeffB (algebraMap Γ T.B (T.teich z * V))) σ = ‖z‖
  rw [coeffB_algebraMap, T.gaussNorm_zcoeff_mul (rad_pos ρ0 σ) (rad_lt_one ρ0 σ)
    (T.convergesAt_teich z _) (T.convergesAt_of_mem_int hV (rad_pos ρ0 σ) (rad_lt_one ρ0 σ)),
    T.gaussNorm_teich z (rad_pos ρ0 σ),
    T.gaussNorm_eq_one_of_mem_int hV h1 (rad_pos ρ0 σ) (rad_lt_one ρ0 σ), mul_one]
end GroundTheory.PAdicHodge.TeichLift
