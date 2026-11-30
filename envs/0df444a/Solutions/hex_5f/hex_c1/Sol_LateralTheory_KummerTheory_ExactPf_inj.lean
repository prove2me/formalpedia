-- Prove2me | solution 1 for LateralTheory.KummerTheory.ExactPf.inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:21.367137+00:00
-- url     : https://prove2.me/submissions/af5bbe82-7a6a-4a16-a7f5-8cd4028ac781

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_31.hex_e6.Def_Development_EtaleCohomology_KummerTheory_ExactPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExactPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.ExactPf
theorem _root_.solution (F : Shv R) (m : ℤ) : Injective ((res R F).X m) := by
  unfold res; infer_instance
end LateralTheory.KummerTheory.ExactPf
