-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.along_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:19:28.897346+00:00
-- url     : https://prove2.me/submissions/f296d83c-e0ba-4612-a336-5f65dd8577bb

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.Tr
namespace _root_.GlobalTheory.EtC.Tr
theorem _root_.solution {X Z : Scheme.{0}} (g : X ⟶ Z)
    (F : _root_.GlobalTheory.EtC.Shv R) (n : ℤ) :
    _root_.GlobalTheory.EtC.Tr.along R F n ((_root_.GlobalTheory.EtC.free R).map (yoneda.map g)) =
      _root_.GlobalTheory.EtC.pull R (_root_.GlobalTheory.EtC.sch.map g) F n := by
  unfold _root_.GlobalTheory.EtC.Tr.along _root_.GlobalTheory.EtC.pull
  rw [_root_.GlobalTheory.EtC.Tr.chainMap_free]
end _root_.GlobalTheory.EtC.Tr
end GlobalTheory.EtC.Tr
