-- Prove2me | solution 1 for GlobalTheory.T.exists_simplicial_labelled_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:29:29.749787+00:00
-- url     : https://prove2.me/submissions/963fa760-f2a8-49fb-bb8d-937ffd7314d1

import Mathlib
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinement
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b4.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSimplicialLabelledRefinement
import Definitions.hex_b6.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSimplicialLabelledRefinementStatement
import Theorems.hex_9a.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Fan_SimplicialLabelRefinement_exists_simpLab_refinement
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_PolFan_exists_simpLab_refinement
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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → ∃ φ lab : InvFun O, IsPolyFan bar q φ ∧ IsTwG w0 φ ∧ IsTwG w0 lab ∧ SimpLab bar q φ lab ∧ Subordinate bar q φ ψ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement.exists_simpLab_refinement | exact GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement.exists_simpLab_refinement | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.SimplicialLabelRefinement.exists_simpLab_refinement <;> assumption)
end _root_.GlobalTheory.T
