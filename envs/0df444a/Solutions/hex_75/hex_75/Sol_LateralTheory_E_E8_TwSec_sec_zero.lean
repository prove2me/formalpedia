-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.sec_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:09.834766+00:00
-- url     : https://prove2.me/submissions/39e225df-9a70-44c8-aa33-8b2877ff3375

import Definitions.hex_a4.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSuppKillPfSec
import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut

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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec
namespace LateralTheory.E.E8.TwSec
theorem _root_.solution {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0}) :
    ofRings.sec M U 0 = 0 :=
  map_zero _
end LateralTheory.E.E8.TwSec
