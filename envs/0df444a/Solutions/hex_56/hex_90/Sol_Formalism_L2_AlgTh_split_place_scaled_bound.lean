-- Prove2me | solution 1 for Formalism.L2.AlgTh.split_place_scaled_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:49.885502+00:00
-- url     : https://prove2.me/submissions/b9e2312c-03be-49b4-98bd-6c2bf30c19b3

import Definitions.hex_94.hex_db.Def_Formalism_LocalToGlobal_AlgebraicTheory_ColBoundOfPaths
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_4f.hex_47.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EigenFrameDualOf
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Theorems.hex_10.hex_3d.Thm_Formalism_L2_AlgTh_xiConn
import Theorems.hex_e8.hex_d4.Thm_Formalism_L2_AlgTh_split_bound_of_xi_lemmas
import Theorems.hex_94.hex_f8.Thm_Formalism_L2_AlgTh_xiEt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.AlgTh
namespace Formalism.L2.AlgTh
theorem _root_.solution : SelfDualLatticeThetaPadicIntegrality := split_bound_of_xi_lemmas xiEt xiConn
end Formalism.L2.AlgTh
