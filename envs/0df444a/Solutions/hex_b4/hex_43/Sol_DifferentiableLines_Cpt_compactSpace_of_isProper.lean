-- Prove2me | solution 1 for DifferentiableLines.Cpt.compactSpace_of_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:52:28.628339+00:00
-- url     : https://prove2.me/submissions/d776e510-50b6-4619-a723-b20bcca516b1

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
import Theorems.hex_03.hex_3b.Thm_DifferentiableLines_Cpt_exists_tendsto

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
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))
namespace DifferentiableLines.Cpt
theorem _root_.solution {R : Type} [CommRing R] (p : X ⟶ Sp R) [IsProper p] (σ : R →+* ℂ) :
    CompactSpace (PtsOver p (spMap σ)) :=
  ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => by
    obtain ⟨y, hy, h⟩ := exists_tendsto 𝒰 (fun b : PtsOver p (spMap σ) => b.1) p σ fun b => b.2
    exact ⟨⟨y, hy⟩, trivial, (tendsto_subtype_rng (f := id) (x := ⟨y, hy⟩)).2 h⟩⟩
end DifferentiableLines.Cpt
