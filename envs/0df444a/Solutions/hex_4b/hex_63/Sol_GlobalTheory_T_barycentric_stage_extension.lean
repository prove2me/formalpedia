-- Prove2me | solution 1 for GlobalTheory.T.barycentric_stage_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:52.371247+00:00
-- url     : https://prove2.me/submissions/803185db-5c0a-4487-bfec-677cf585d7e5

import Mathlib
import Definitions.hex_48.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCells
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9c.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtension
import Definitions.hex_69.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtensionStatement
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Fan_BarycentricSubdivision_baryStep
import Theorems.hex_dc.hex_ed.Thm_GlobalTheory_PolFan_baryStep
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ lab φ : InvFun O) (i : ℕ), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → IsTwG w0 lab → IsCarrierDim bar q ψ lab → IsTwG w0 φ → IsBaryStage bar q ψ lab φ (i + 1) → ∃ φ' : InvFun O, IsTwG w0 φ' ∧ IsBaryStage bar q ψ lab φ' i := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision.baryStep | exact GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision.baryStep | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision.baryStep <;> assumption)
end _root_.GlobalTheory.T
