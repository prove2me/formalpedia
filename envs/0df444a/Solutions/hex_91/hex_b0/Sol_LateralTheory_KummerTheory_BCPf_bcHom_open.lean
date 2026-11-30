-- Prove2me | solution 1 for LateralTheory.KummerTheory.BCPf.bcHom_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:59.268643+00:00
-- url     : https://prove2.me/submissions/c747681a-db5d-468e-a9f3-62ee184163a5

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_8c.hex_cf.Def_Development_EtaleCohomology_KummerTheory_BcHomIsPullback
import Theorems.hex_40.hex_aa.Thm_LateralTheory_KummerTheory_BCPf_bcHom_isPullback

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BCPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.BCPf
theorem _root_.solution {U X : Scheme.{0}} {R A : CommRingCat.{0}} (f : U ⟶ X) (p : X ⟶ Spec R) (r : U ⟶ Spec R)
    (e : f ≫ p = r) (s : R ⟶ A) [IsOpenImmersion f] : IsOpenImmersion (bcHom f p r e s) :=
  MorphismProperty.of_isPullback (bcHom_isPullback f p r e s).flip ‹_›
end LateralTheory.KummerTheory.BCPf
