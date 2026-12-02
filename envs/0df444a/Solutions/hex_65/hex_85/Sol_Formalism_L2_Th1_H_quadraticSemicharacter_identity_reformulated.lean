-- Prove2me | solution 1 for Formalism.L2.Th1.H.quadraticSemicharacter_identity_reformulated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:55:46.652988+00:00
-- url     : https://prove2.me/submissions/8e4689cb-6792-44f8-9aad-427abccff191

import Definitions.hex_f2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_FinalKappa
import Definitions.hex_d0.hex_dc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodLocStd
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_Th1_H_localStandard
import Theorems.hex_0b.hex_14.Thm_Formalism_L2_Th1_H_kappaExists
import Theorems.hex_0f.hex_8a.Thm_Formalism_L2_Th1_H_quadraticSemicharacters_of_fact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : quadraticSemicharacterIdentityReformulated := quadraticSemicharacters_of_fact localStandard kappaExists
end Formalism.L2.Th1.H
