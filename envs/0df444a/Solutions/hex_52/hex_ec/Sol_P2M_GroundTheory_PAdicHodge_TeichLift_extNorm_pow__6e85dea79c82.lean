-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:06.096487+00:00
-- url     : https://prove2.me/submissions/bd91ee8a-13d4-4003-a668-b06570849ad5

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) (x : T.RobbaExt σ) (k : ℕ) :
    T.extNorm σ ρ (x ^ k) = T.extNorm σ ρ x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, extNorm_one]
  | succ k ih => rw [pow_succ, extNorm_mul, ih, pow_succ]
end GroundTheory.PAdicHodge.TeichLift
