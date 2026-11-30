-- Prove2me | solution 1 for PI.OpWords.opBound_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:40:53.767504+00:00
-- url     : https://prove2.me/submissions/beb485a6-f649-473c-9986-1092344d7f20

import Definitions.hex_32.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_DivideAll
import Definitions.hex_56.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_PolarizationBihomogeneous
import Definitions.hex_48.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_PairingPowMemSymbolRange
import Definitions.hex_e5.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaMain
import Definitions.hex_1e.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_IsWeightedHomogeneousPairingLeft
import Definitions.hex_b9.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_Assemble
import Theorems.hex_2f.hex_8b.Thm_PI_OpWords_opWords_of
import Theorems.hex_20.hex_74.Thm_PI_OpWords_pairingDivisibility
import Theorems.hex_c9.hex_5c.Thm_PI_OpWords_pairingPowMemSymbolRange
import Theorems.hex_39.hex_03.Thm_PI_OpWords_pairingWeightCancel
import Theorems.hex_6e.hex_07.Thm_PI_OpWords_polarizationBihomogeneous
import Theorems.hex_10.hex_0f.Thm_PI_OpWords_rttRelation
import Theorems.hex_10.hex_ad.Thm_PI_OpWords_symbolMapBihomogeneous
import Theorems.hex_17.hex_b7.Thm_PI_OpWords_symbolMapInjective
import Theorems.hex_e8.hex_07.Thm_PI_OpWords_symbolMapMulLeft
import Theorems.hex_94.hex_cf.Thm_PI_OpWords_symbolMapMulRight
import Theorems.hex_6a.hex_7e.Thm_PI_OpWords_weightOfEigenvector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.OpWords
namespace PI.OpWords
theorem _root_.solution (hV : Vanish) : Formalism.MainNotions.TestSideCounting.OpBound :=
  opWords_of symbolMapInjective symbolMapMulLeft symbolMapMulRight symbolMapBihomogeneous weightOfEigenvector
    polarizationBihomogeneous rttRelation pairingWeightCancel pairingDivisibility hV pairingPowMemSymbolRange
end PI.OpWords
