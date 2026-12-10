-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.d0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:49:19.378728+00:00
-- url     : https://prove2.me/submissions/94595712-6a99-48c0-9112-852d38085d71

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_5f.hex_e9.Thm_GlobalTheory_PDForm_LiftRes_liftOneFormsToCompatible_apply
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution (U : AffOp D.X) (b : Sec D.s U.unop.1) : (KL Λ).d0 U (Λ.e U b) = f1 Λ U (KaehlerDifferential.D D.R _ b) := by
  rw [liftOneFormsToCompatible_apply, SemiHom.m1_D]; rfl
end GlobalTheory.PDForm.LiftRes
