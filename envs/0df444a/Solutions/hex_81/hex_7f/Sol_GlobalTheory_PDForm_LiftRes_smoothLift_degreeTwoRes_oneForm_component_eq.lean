-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.smoothLift_degreeTwoRes_oneForm_component_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T11:49:01.493668+00:00
-- url     : https://prove2.me/submissions/799f3248-82e7-4284-bbdb-1bbb5a18c87d

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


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
theorem _root_.solution {k : (KL Λ).T2} {w : Tot2 (OAff D.s)} (h : Λ.Res2 k w) (U V : AffOp D.X) (a : U ⟶ V) :
    k.2.1 U V a = f1 Λ V (w.2.1 U V a) := h.2.1 U V a
end GlobalTheory.PDForm.LiftRes
