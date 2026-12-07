-- Prove2me | solution 2 for Formalism.L2.DIV.nablaDeltaBaseChangeAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:03:08.995608+00:00
-- url     : https://prove2.me/submissions/0fcfb530-d42e-4887-b4cc-7ccd7fd715cb

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_99.hex_5a.Thm_Formalism_L2_DIV_nabDelBaseChangeAt_of
import Theorems.hex_73.hex_81.Thm_Formalism_L2_DIV_baseChangeDualFrame_holds
import Theorems.hex_ea.hex_b8.Thm_Formalism_L2_DIV_nablaDeltaBaseChange_holds
import Theorems.hex_fa.hex_30.Thm_Formalism_L2_DIV_dualFrameLattice_holds
import Theorems.hex_b4.hex_71.Thm_Formalism_L2_DIV_nablaLeVV_holds
import Theorems.hex_b6.hex_fa.Thm_Formalism_L2_DIV_tauLatticeLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : NabDelBaseChangeAt :=
  nabDelBaseChangeAt_of nablaDeltaBaseChange_holds nablaLeVV_holds tauLatticeLattice_holds dualFrameLattice_holds
    baseChangeDualFrame_holds
end Formalism.L2.DIV
