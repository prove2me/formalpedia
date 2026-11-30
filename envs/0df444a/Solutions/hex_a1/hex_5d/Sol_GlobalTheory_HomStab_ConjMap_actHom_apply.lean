-- Prove2me | solution 1 for GlobalTheory.HomStab.ConjMap.actHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:03:02.070012+00:00
-- url     : https://prove2.me/submissions/eabcbed9-dc2f-4415-9dab-cd011ef3be72

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_8f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_InnerAutActsTriviallyGroupHomology
import Definitions.hex_31.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyMapEqOfInnerConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.ConjMap
namespace GlobalTheory.HomStab.ConjMap
theorem _root_.solution {k G : Type} [CommRing k] [Group G] (B : Rep k G) (g : G) (x : B) :
    (actHom B g).hom x = B.ρ g x := rfl
end GlobalTheory.HomStab.ConjMap
