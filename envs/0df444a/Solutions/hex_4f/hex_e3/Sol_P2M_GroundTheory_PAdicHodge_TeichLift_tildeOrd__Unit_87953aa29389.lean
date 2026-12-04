-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_tildeOrd__Unit_87953aa29389
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:44:38.653656+00:00
-- url     : https://prove2.me/submissions/3240be76-a2f9-4fed-94e6-58161fb8123c

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Theorems.hex_90.hex_13.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coe__Unit_108fa2d109ad
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one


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
open Module PhiModule
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
  [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : T.tildeOrd (πUnit T) = 1 := by
  rw [T.tildeOrd_eq (b := TeichFrob.πEdag T) (by rw [coe_πUnit]; rfl)]
  show T.ordB (algebraMap Γ T.B T.π) = 1
  have h1 : algebraMap Γ T.B T.π = ((T.piB ^ (1 : ℤ) : T.Bˣ) : T.B) * algebraMap Γ T.B 1 := by
    rw [map_one, mul_one, zpow_one, piB_val]
  rw [h1]
  exact T.ordB_piB_zpow_mul _ (by rw [map_one]; exact one_ne_zero)
end GroundTheory.PAdicHodge.TeichLift
