-- Prove2me | solution 1 for GlobalTheory.TorRef.posPart_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:12:15.069086+00:00
-- url     : https://prove2.me/submissions/5c5b5b22-f9f5-4310-ab03-1c24d6f481ed

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O]
variable (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.TorRef
theorem _root_.solution (B : X → X → ℝ) : (posPart φ).eval X B = max (φ.eval X B) 0 := rfl
end GlobalTheory.TorRef
