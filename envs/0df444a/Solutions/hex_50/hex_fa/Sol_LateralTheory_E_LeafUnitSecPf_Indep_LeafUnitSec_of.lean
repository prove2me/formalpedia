-- Prove2me | solution 1 for LateralTheory.E.LeafUnitSecPf.Indep.LeafUnitSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:03:49.572126+00:00
-- url     : https://prove2.me/submissions/7a952fd2-a902-4371-9786-4ff765434c30

import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Theorems.hex_f9.hex_f6.Thm_LateralTheory_E_LeafUnitSecPf_Indep_LeafTwGenIndep_of
import Theorems.hex_c0.hex_f5.Thm_LateralTheory_E_LeafUnitSecPf_LeafUnitSec_of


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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf LateralTheory.E.LeafUnitSecPf.Indep
namespace LateralTheory.E.LeafUnitSecPf.Indep
theorem _root_.solution (hP : LateralTheory.E.LeafOneSpecPf.LeafPrimCover) (hL : LeafPowLocal) :
    LateralTheory.E.LeafOneExistsPf.LeafUnitSec :=
  LateralTheory.E.LeafUnitSecPf.LeafUnitSec_of hP (LeafTwGenIndep_of hL)
end LateralTheory.E.LeafUnitSecPf.Indep
