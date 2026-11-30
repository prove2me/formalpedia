-- Prove2me | solution 1 for LateralTheory.E.LocSecPfB.LocSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:47.231135+00:00
-- url     : https://prove2.me/submissions/248e709b-6ed1-4fb7-b024-afd02623643f

import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA
import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Theorems.hex_85.hex_72.Thm_LateralTheory_E_LocSecPfB_locSecB_of
import Theorems.hex_7d.hex_f1.Thm_LateralTheory_E_LocSecPfA_locSecA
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfB
namespace LateralTheory.E.LocSecPfB
theorem _root_.solution (h1 : HomSec) (h2 : ClassSec) : LateralTheory.E.LeafLocPf.LocSec :=
  LateralTheory.E.LocSecPf.LocSec_of LateralTheory.E.LocSecPfA.locSecA (locSecB_of h1 h2)
end LateralTheory.E.LocSecPfB
