-- Prove2me | solution 2 for GlobalTheory.Ex.TateInh.homOfIso_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:19.706075+00:00
-- url     : https://prove2.me/submissions/ed690228-c50e-4664-acd2-c312509ee564

import Mathlib
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex
variable {O : Type} [CommRing O]
open GlobalTheory.Ex.TateInh
theorem solution {N N' : NumD O} (I : NumD.Iso N N') (g : N.Gt) (g' : N'.Gt) :
    (homOfIso I).Rel g g' ↔ I.Rel g g' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
