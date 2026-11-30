-- Prove2me | solution 1 for P2M_GlobalTheory_HomStab_Row_hMap_zero__8fe51b81e986
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:35.12998+00:00
-- url     : https://prove2.me/submissions/26037c3b-8295-4d00-8db6-bbc857a35e9a

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_05.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_HomologyRowExactOfStabilisationPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.Row
namespace GlobalTheory.HomStab.Row
theorem _root_.solution {k G : Type} [CommRing k] [Group G] (A B : Rep k G) (n : ℕ) :
    hMap (0 : A ⟶ B) n = 0 := by
  simp [hMap, groupHomology.map]
  rfl
end GlobalTheory.HomStab.Row
