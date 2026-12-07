-- Prove2me | solution 2 for GlobalTheory.HomStab.ShapiroZero.linkExactnessStability_hom_fact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:06:20.465915+00:00
-- url     : https://prove2.me/submissions/2a4e3ab8-824a-4826-a729-69c463c7a85c

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_cd.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ShapiroIsIsoGroupHomologyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.ShapiroZero
theorem solution {k G : Type} [CommRing k] [Group G] (B : Rep k G) (v : B.V) :
    (groupHomology.H0Iso B).hom.hom ((groupHomology.H0π B).hom v) = Representation.Coinvariants.mk B.ρ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
