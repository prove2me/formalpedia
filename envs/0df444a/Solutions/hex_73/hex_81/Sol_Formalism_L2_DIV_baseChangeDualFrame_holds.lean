-- Prove2me | solution 1 for Formalism.L2.DIV.baseChangeDualFrame_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:14.567164+00:00
-- url     : https://prove2.me/submissions/52b70eca-57ae-41e1-833b-f1f8ca9e64f1

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_5e.hex_eb.Thm_Formalism_L2_DIV_du_dualFr_tl
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds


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
theorem _root_.solution : BaseChangeDualFr := by
  intro K K' _ _ _ _ j n M hM
  exact du_dualFr_tl latticeBasisExists_holds j M hM
end Formalism.L2.DIV
