-- Prove2me | solution 1 for GlobalTheory.UnifCoord.top_le_ptHom_preimage_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:42:02.851632+00:00
-- url     : https://prove2.me/submissions/041df818-2ae6-4735-b084-794f9f311ecd

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIsoAppLEOfOpensRange
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqPtHomOfIsLocalRing
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.UnifCoord
open Filter Topology
namespace GlobalTheory.UnifCoord
theorem _root_.solution {R : Type} [CommRing R] (W : WeierstrassCurve R) (f : R →+* ℂ)
    (P : Fin 3 → ℂ) (hP : IsUnimodularSol (W.map f) P) (i : Fin 3) :
    ⊤ ≤ ptHom W f P hP ⁻¹ᵁ coordOpen W i ↔ P i ≠ 0 := by
  rw [ptHom_preimage_coordOpen]
  constructor
  · intro h h0
    rw [h0, PrimeSpectrum.basicOpen_zero] at h
    exact h (Set.mem_univ (default : PrimeSpectrum ℂ))
  · intro h p _ hp
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp (isUnit_iff_ne_zero.2 h))
end GlobalTheory.UnifCoord
