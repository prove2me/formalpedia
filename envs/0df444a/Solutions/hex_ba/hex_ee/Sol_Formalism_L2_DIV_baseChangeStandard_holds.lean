-- Prove2me | solution 1 for Formalism.L2.DIV.baseChangeStandard_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:55.046188+00:00
-- url     : https://prove2.me/submissions/a15f9a0f-13d1-4d77-8f1f-ed732550202b

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_78.hex_d6.Thm_Formalism_L2_DIV_bc_gen_bid
import Theorems.hex_88.hex_8e.Thm_Formalism_L2_DIV_bc_gen_word
import Theorems.hex_c2.hex_9c.Thm_Formalism_L2_DIV_bc_bcPol_span
import Theorems.hex_81.hex_af.Thm_Formalism_L2_DIV_nb_delStd_eq
import Theorems.hex_0b.hex_6a.Thm_Formalism_L2_DIV_nb_nabStd_eq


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
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution : BaseChangeStd := by
  intro K K' _ _ _ _ j ι _ n lam
  constructor
  · rw [nb_nabStd_eq, nb_nabStd_eq, bc_bcPol_span, ← bc_gen_bid]
  · rw [nb_delStd_eq, nb_delStd_eq, bc_bcPol_span, ← bc_gen_word]
end Formalism.L2.DIV
