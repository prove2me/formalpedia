-- Prove2me | solution 1 for GlobalTheory.TorRef.evalR_posPart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:02:48.377858+00:00
-- url     : https://prove2.me/submissions/d1406d69-7acc-45e6-8e72-7f9c9f10d78b

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_TorRef_posPart_evalR
import Theorems.hex_53.hex_43.Thm_GlobalTheory_PolFan_IsPolFanOn_evalR_nonneg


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
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.TorRef
theorem _root_.solution (hF : IsPolFanOn bar φ X) {B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} (hB : B ∈ psdCone bar X) :
    evalR (posPart φ) B = evalR φ B := by
  rw [posPart_evalR, max_eq_left (hF.evalR_nonneg hB)]
end GlobalTheory.TorRef
