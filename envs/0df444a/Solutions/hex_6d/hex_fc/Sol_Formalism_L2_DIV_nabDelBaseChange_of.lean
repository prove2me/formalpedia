-- Prove2me | solution 1 for Formalism.L2.DIV.nabDelBaseChange_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:07.109568+00:00
-- url     : https://prove2.me/submissions/5e9735b6-d5aa-4f01-83c0-824339d88f6a

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_ba.hex_ee.Thm_Formalism_L2_DIV_baseChangeStandard_holds
import Theorems.hex_59.hex_59.Thm_Formalism_L2_DIV_bc_transLat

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
theorem _root_.solution (h1 : NabIndep) (h2 : DelIndep) (h3 : NabDelLoc) : NabDelBaseChange := by
  intro K K' _ _ _ _ j ι _ n lam M hM
  constructor
  · exact bc_transLat j lam _ _ (baseChangeStandard_holds K K' j ι n lam).1 M hM
      (fun w' B B' hB hB' F => h1 K' ι n lam w' _ B B' hB hB' F)
      (fun w B hB => (h3 K ι n lam M hM w B hB).1)
  · exact bc_transLat j lam _ _ (baseChangeStandard_holds K K' j ι n lam).2 M hM
      (fun w' B B' hB hB' F => h2 K' ι n lam w' _ B B' hB hB' F)
      (fun w B hB => (h3 K ι n lam M hM w B hB).2)
end Formalism.L2.DIV
