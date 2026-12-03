-- Prove2me | solution 1 for eichlerTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:08.435953+00:00
-- url     : https://prove2.me/submissions/699c1acd-e4ad-4da5-8cc0-ccd3cc3887e1

import Definitions.hex_0c.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_FvecCastSucc
import Definitions.hex_48.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_MXMulVecMid
import Definitions.hex_2f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_HermitianXiOrthogonal
import Definitions.hex_c5.hex_09.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EichlerTau
import Theorems.hex_78.hex_dc.Thm_PI_PolynomialProperness_TauN_neFacts
import Theorems.hex_58.hex_ce.Thm_PI_PolynomialProperness_mxFacts
import Theorems.hex_ac.hex_5e.Thm_PI_PolynomialProperness_tauMem_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C2.TauMem :=
  PI.PolynomialProperness.tauMem_of PI.PolynomialProperness.mxFacts PI.PolynomialProperness.TauN.neFacts
