-- Prove2me | solution 1 for GlobalTheory.LatHecke.finrank_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:14:07.327636+00:00
-- url     : https://prove2.me/submissions/e3c24118-b97c-4198-8eef-95d141f423e8

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QBinomialSumCardQuotientSubspacesStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomial
import Theorems.hex_90.hex_f3.Thm_GlobalTheory_LatHecke_card_red
import Theorems.hex_cf.hex_e9.Thm_GlobalTheory_LatHecke_finite_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatHecke
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] {r : ℕ}
variable [IsFractionRing O K]
namespace GlobalTheory.LatHecke
theorem _root_.solution [Finite (ResidueField O)] (L : Lat O K r) :
    Module.finrank (ResidueField O) (Red L.1) = r := by
  haveI := finite_red L
  haveI : Module.Finite (ResidueField O) (Red L.1) := Module.Finite.of_finite
  have h := card_red L
  rw [Module.natCard_eq_pow_finrank (K := ResidueField O)] at h
  exact Nat.pow_right_injective (two_le_qRes (O := O)) h
end GlobalTheory.LatHecke
