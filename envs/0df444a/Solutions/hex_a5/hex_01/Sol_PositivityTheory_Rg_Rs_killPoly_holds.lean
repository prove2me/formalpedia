-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.killPoly_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:07:36.670489+00:00
-- url     : https://prove2.me/submissions/00f3aa27-73f9-494f-90c0-1ea68df2fa66

import Mathlib
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_bc.hex_7e.Def_Development_WeilBound_SimpleEigenvalues_SimpleEigenvalueExtension_SimEig
import Definitions.hex_42.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_ExistsContDiffEventuallyEq
import Definitions.hex_6b.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PolynomialKilling_KillPoly4
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Theorems.hex_aa.hex_64.Thm_PositivityTheory_Rg_Rs_KillingPolynomialDegreeFour_killPoly4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory.Rg.Rs
open JKillPoly
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : KillPoly := KillingPolynomialDegreeFour.killPoly4
end PositivityTheory.Rg.Rs
