-- Prove2me | solution 1 for GlobalTheory.PDForm.Pr.lineModFour_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:33.680518+00:00
-- url     : https://prove2.me/submissions/e72389a3-246e-496d-8f0c-faa640af3006

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Theorems.hex_a6.hex_ae.Thm_GlobalTheory_PDForm_Lift_lineModFour_ideal
import Theorems.hex_cb.hex_81.Thm_GlobalTheory_SmoothLift_Data_lineModFour_ideal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDForm
open GlobalTheory.SmoothLift
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm
namespace Pr
theorem _root_.solution : Pr.lineModFour.T.J ≠ ⊥ ∧ Pr.lineModFour.T.J ≠ ⊤ := Lift.lineModFour_ideal
end Pr
end GlobalTheory.PDForm
