-- Prove2me | solution 1 for P2M_LateralTheory_E_GenPf_Gen_of__18a00161f8c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:12:17.624469+00:00
-- url     : https://prove2.me/submissions/4104b30a-79a3-4867-b409-74f465fbe6ac

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_4d.hex_d6.Thm_LateralTheory_E_GenPf_Gen_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution (hR : LateralTheory.E.MulPf.RootPow) : LateralTheory.E.MulPf.Gen := Gen_of hR
end LateralTheory.E.GenPf
