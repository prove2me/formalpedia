-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.FreeCovPf.LeafFreeCov_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:28.726514+00:00
-- url     : https://prove2.me/submissions/db13854b-f6df-4450-bb9b-9255c0c273fa

import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ba.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
import Theorems.hex_8c.hex_5d.Thm_LateralTheory_CohomologicalPurity_FreeCovPf_main
import Theorems.hex_85.hex_bd.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyPf_main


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.FreeCovPf
variable {X : Scheme.{0}} (U V : X.Opens)
namespace LateralTheory.CohomologicalPurity.FreeCovPf
theorem _root_.solution : LateralTheory.CohomologicalPurity.Thom.LeafFreeCov := fun R _ _ U V => main U V R
end LateralTheory.CohomologicalPurity.FreeCovPf
