-- Prove2me | solution 1 for LateralTheory.KummerTheory.LhNatPf.rst_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:05.948944+00:00
-- url     : https://prove2.me/submissions/0ffb3a25-22a0-4495-95fe-dbd5bfbbcc08

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_f1.hex_6b.Def_Development_EtaleCohomology_KummerTheory_LhNatPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LhNatPf
namespace LateralTheory.KummerTheory.LhNatPf
theorem _root_.solution {X S : Scheme.{0}} (p : X ⟶ S) {V U : Over S} (g : V ⟶ U) :
    LateralTheory.KummerTheory.LHCut.rst p g ≫ pullback.snd p U.hom = pullback.snd p V.hom ≫ g.left := by
  unfold LateralTheory.KummerTheory.LHCut.rst; exact pullback.lift_snd _ _ _
end LateralTheory.KummerTheory.LhNatPf
