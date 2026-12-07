-- Prove2me | solution 2 for Rep.indBotMap_indBotMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:44.584383+00:00
-- url     : https://prove2.me/submissions/7cb38d0b-5a6b-4de9-a460-e218d2c86e30

import Mathlib
import Definitions.hex_81.hex_a1.Def_GroupCohomology_TateCohomology
import Definitions.hex_46.hex_ac.Def_GroupCohomology_TateDimensionShift
import Definitions.hex_62.hex_30.Def_GroupCohomology_TateDimensionShiftMaps

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep MonoidalCategory
theorem solution {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G} (φ : A ⟶ B) (g : G) (a : A) :
    (Rep.indBotMap φ).hom (A.indBotMk g a) = B.indBotMk g (φ.hom a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
