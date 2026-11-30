-- Prove2me | solution 1 for LateralTheory.EtaleTrace.ltwo_fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:44.086181+00:00
-- url     : https://prove2.me/submissions/552842e2-f76e-4759-b580-b0272d7b956c

import Definitions.hex_c3.hex_78.Def_Development_EtaleCohomology_EtaleTrace_LTwoHPf
import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (R : Type) [CommRing R] {X Y : Type} (g : X ⟶ Y) (x : X) :
    ((ModuleCat.free (ULift.{1} R)).map (uliftFunctor.{1}.map g)).hom
      (ModuleCat.freeMk (X := uliftFunctor.{1}.obj X) (ULift.up x)) =
      ModuleCat.freeMk (X := uliftFunctor.{1}.obj Y) (ULift.up (g x)) :=
  Finsupp.mapDomain_single
end LateralTheory.EtaleTrace
