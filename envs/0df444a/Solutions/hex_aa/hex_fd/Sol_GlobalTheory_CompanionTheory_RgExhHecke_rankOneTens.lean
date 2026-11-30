-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.rankOneTens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:23.110702+00:00
-- url     : https://prove2.me/submissions/de8400da-267b-4320-ae3c-d611002f8762

import Mathlib
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
import Definitions.hex_1c.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeRankOne
import Theorems.hex_92.hex_80.Thm_GlobalTheory_CompanionTheory_RgExhHecke_cminor_tensE_apply
import Theorems.hex_04.hex_52.Thm_GlobalTheory_CompanionTheory_RgExhHecke_minorOp_apply
import Theorems.hex_6b.hex_a7.Thm_GlobalTheory_CompanionTheory_RgExhHecke_qdet_eq_capelliC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL ReciprocityTheory.ChartRestriction.DS.Lap.Capelli CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgExhHecke
theorem _root_.solution : ∀ (m : ℕ) (X : GMod (m + 1)) (u : ℂ),
    qdet (tensE X) u = (qdet X.E u).compLeft (Fin (m + 1)) + minorOp X (u - 1) := by
  intro m X u
  rw [qdet_eq_capelliC, qdet_eq_capelliC]
  refine LinearMap.ext fun f => funext fun d => ?_
  rw [capelliC, capelliC, cminor_tensE_apply X m id id u f d]
  simp only [LinearMap.add_apply, Pi.add_apply, minorOp_apply, LinearMap.compLeft_apply,
    Function.comp_apply, id_eq, Function.id_comp]
  simp
end GlobalTheory.CompanionTheory.RgExhHecke
