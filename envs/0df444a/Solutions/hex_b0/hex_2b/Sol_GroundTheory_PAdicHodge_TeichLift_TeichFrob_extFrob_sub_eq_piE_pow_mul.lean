-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_sub_eq_piE_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:57.872012+00:00
-- url     : https://prove2.me/submissions/2a5075d0-684a-4857-afca-d700ffbb7bcb

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Theorems.hex_ab.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_piE_mul_piInvE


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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {ρ : Set.Ioo (0 : ℝ) 1} (N : ℕ) (w : T.RobbaExt ρ) :
    F.extFrob ρ w - T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) w =
      T.piE (F.powRadius ρ) ^ N *
        (T.piInvE (F.powRadius ρ) ^ N * F.extFrob ρ w - T.res (F.powRadius_le_self ρ) w) := by
  have h := T.piE_mul_piInvE (F.powRadius ρ)
  have h' : T.piE (F.powRadius ρ) ^ N * T.piInvE (F.powRadius ρ) ^ N = 1 := by
    rw [← mul_pow, h, one_pow]
  linear_combination (F.extFrob ρ w) * h'.symm
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
