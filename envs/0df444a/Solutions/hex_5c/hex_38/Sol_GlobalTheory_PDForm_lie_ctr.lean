-- Prove2me | solution 1 for GlobalTheory.PDForm.lie_ctr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:27.852669+00:00
-- url     : https://prove2.me/submissions/ea71dd5b-cc25-43aa-89d5-f33451eab102

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
import Theorems.hex_72.hex_37.Thm_GlobalTheory_PDForm_ctr_ctr
import Theorems.hex_ec.hex_bc.Thm_GlobalTheory_PDForm_lie_apply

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)
namespace GlobalTheory.PDForm
theorem _root_.solution (x : DR R B) : lie v (ctr v x) = ctr v (lie v x) := by
  rw [lie_apply, lie_apply, ctr_ctr, map_zero, zero_add, map_add, ctr_ctr, add_zero]
end GlobalTheory.PDForm
