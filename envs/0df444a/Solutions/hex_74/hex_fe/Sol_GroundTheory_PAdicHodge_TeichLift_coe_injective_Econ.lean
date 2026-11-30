-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coe_injective_Econ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:08.32698+00:00
-- url     : https://prove2.me/submissions/ad11b047-5f57-4089-8a3d-5d83cf6dac30

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Theorems.hex_04.hex_0f.Thm_GroundTheory_PAdicHodge_TeichLift_coe_eq_zero_Econ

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
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : Function.Injective ((↑) : T.Econ ρ0 → T.RobbaExt ρ0) := fun a b hab =>
  sub_eq_zero.1 (T.coe_eq_zero_Econ (by rw [Completion.coe_sub, hab, sub_self]))
end GroundTheory.PAdicHodge.TeichLift
