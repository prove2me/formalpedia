-- Prove2me | solution 1 for LateralTheory.E.LocSecPfC.LocSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:05.78665+00:00
-- url     : https://prove2.me/submissions/70ba8f0c-c818-4123-bb88-433b1a2181a1

import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
import Theorems.hex_28.hex_84.Thm_LateralTheory_E_LocSecPfC_homSec
import Theorems.hex_6f.hex_a8.Thm_LateralTheory_E_LocSecPfB_LocSec_of
import Theorems.hex_45.hex_90.Thm_LateralTheory_E_LocSecPf_LocSec_of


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
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfC
variable (R : Type) [CommRing R] (X : Scheme.{0})
namespace LateralTheory.E.LocSecPfC
theorem _root_.solution (h2 : LateralTheory.E.LocSecPfB.ClassSec) : LateralTheory.E.LeafLocPf.LocSec :=
  LateralTheory.E.LocSecPfB.LocSec_of homSec h2
end LateralTheory.E.LocSecPfC
