-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.convergesAt_zcoeff_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:34.471606+00:00
-- url     : https://prove2.me/submissions/ce3d8da3-e768-420a-98b8-75ce19e8c29a

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit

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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [CompleteSpace L]
omit [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : Γ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : ConvergesAt (T.zcoeff x) ρ) (hy : ConvergesAt (T.zcoeff y) ρ) :
    ConvergesAt (T.zcoeff (x - y)) ρ := by
  rw [sub_eq_add_neg]
  exact T.convergesAt_zcoeff_add hρ0 hρ1 hx (T.convergesAt_zcoeff_neg hρ0 hρ1 hy)
end GroundTheory.PAdicHodge.TeichLift
