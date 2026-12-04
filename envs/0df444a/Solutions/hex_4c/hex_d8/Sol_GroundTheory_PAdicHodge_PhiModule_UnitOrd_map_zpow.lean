-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:41:45.968904+00:00
-- url     : https://prove2.me/submissions/94c8e37c-f347-4f85-8aed-ed04ab5f498c

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Theorems.hex_04.hex_11.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_inv
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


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
open GroundTheory.PAdicHodge.PhiModule GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable {R : Type*} [CommRing R] {φ : R →+* R} (v : UnitOrd R φ)
namespace GroundTheory.PAdicHodge.PhiModule.UnitOrd
theorem _root_.solution (a : Rˣ) (k : ℤ) : v.ord (a ^ k) = k * v.ord a := by
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, v.map_pow]
  · rw [zpow_negSucc, v.map_inv, v.map_pow, Int.negSucc_eq]; push_cast; ring
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
