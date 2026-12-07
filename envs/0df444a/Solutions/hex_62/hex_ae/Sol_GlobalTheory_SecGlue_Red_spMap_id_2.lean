-- Prove2me | solution 2 for GlobalTheory.SecGlue.Red.spMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:14.422256+00:00
-- url     : https://prove2.me/submissions/8e9d74d2-7699-47cc-8167-8000e1950a21

import Mathlib
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombIn
import Definitions.hex_94.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapEqOfRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecGlue GlobalTheory.SecGlue.Red
theorem solution (A : Type) [CommRing A] : spMap (RingHom.id A) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
