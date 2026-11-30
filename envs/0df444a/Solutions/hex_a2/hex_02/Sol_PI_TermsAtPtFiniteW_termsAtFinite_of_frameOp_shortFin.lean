-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.termsAtFinite_of_frameOp_shortFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:37.647919+00:00
-- url     : https://prove2.me/submissions/4b63884b-45d4-435e-89d6-59deffd0fdfb

import Mathlib
import Definitions.hex_a9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedZ
import Definitions.hex_0c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatRed
import Definitions.hex_d3.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatIntegralHolds
import Definitions.hex_fc.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellMain
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
import Definitions.hex_ed.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_RightInvHolds
import Definitions.hex_f8.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolveAlt
import Definitions.hex_ff.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_DdSPowLeOne
import Definitions.hex_dc.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFinAlt
import Definitions.hex_42.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_TermsAtFiniteOfFrameOpShortFin
import Theorems.hex_13.hex_d6.Thm_PI_TermsAtPtFiniteW_carrierRow_holds
import Theorems.hex_be.hex_77.Thm_PI_TermsAtPtFiniteW_cellReduce_holds
import Theorems.hex_41.hex_c7.Thm_PI_TermsAtPtFiniteW_fInt_holds
import Theorems.hex_62.hex_79.Thm_PI_TermsAtPtFiniteW_fixedZhat_of
import Theorems.hex_2d.hex_11.Thm_PI_TermsAtPtFiniteW_heisOp_holds
import Theorems.hex_e9.hex_b3.Thm_PI_TermsAtPtFiniteW_resFin_holds
import Theorems.hex_57.hex_b3.Thm_PI_TermsAtPtFiniteW_rightInv_holds
import Theorems.hex_27.hex_a1.Thm_PI_TermsAtPtFiniteW_rowsDep_holds
import Theorems.hex_65.hex_d8.Thm_PI_TermsAtPtFiniteW_skewSolve_holds
import Theorems.hex_b4.hex_1c.Thm_PI_TermsAtPtFiniteW_termsAtFinite_of
import Theorems.hex_37.hex_59.Thm_PI_TermsAtPtFiniteW_zhatIntegral_holds
import Theorems.hex_b4.hex_ff.Thm_PI_TermsAtPtFiniteW_zhatReduce_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (hF : FrameOp) (hS : ShortFin) (D : D7) (u u' : D.what₂.Word) :
    TermsAtFinite D u u' :=
  termsAtFinite_of (zhatReduce_of cellReduce_holds hF carrierRow_holds zhatIntegral_holds)
    (fixedZhat_of heisOp_holds skewSolve_holds hS rowsDep_holds rightInv_holds fInt_holds resFin_holds) D u u'
end PI.TermsAtPtFiniteW
