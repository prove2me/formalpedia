-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc.ne_zero_of_top_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:14.348265+00:00
-- url     : https://prove2.me/submissions/53699ae7-3016-466d-b8e9-695e7a254d3f

import Mathlib
import Definitions.hex_b4.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrPointAnalyticDiscStatement
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAlgebraMapOfIntegralAtHeightOnePrimesStatement
import Definitions.hex_8a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscRatioGrowth
import Theorems.hex_6f.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_genPt_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc
open GlobalTheory.CompanionTheory.Ar.CptModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc
theorem _root_.solution {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (f : R)
    (hW : ⊤ ≤ (pt φ) ⁻¹ᵁ (PrimeSpectrum.basicOpen f : (Spec (CommRingCat.of R)).Opens)) : φ f ≠ 0 := by
  have h1 : genPt (pt φ) ∈ (PrimeSpectrum.basicOpen f : (Spec (CommRingCat.of R)).Opens) :=
    hW (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)
  have h2 : f ∉ (genPt (pt φ)).asIdeal := h1
  rw [genPt_asIdeal] at h2
  exact h2
end GlobalTheory.CompanionTheory.Ar.Flat.PoleDisc
