-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.unit_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:05:41.089251+00:00
-- url     : https://prove2.me/submissions/d2b4c9c8-b4ad-4138-ad4f-2f3ee6876671

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution {S R F : Type} [CommRing S] [CommRing R] [Field F] (ψ : S →+* F) (φ : S →+* R) (hφ : IsLocalHom φ)
    (s : S) (hu : IsUnit (φ s)) : ∃ s', φ s * φ s' = 1 ∧ ψ s' = (ψ s)⁻¹ := by
  have h1 : IsUnit s := hφ.map_nonunit s hu
  obtain ⟨u, rfl⟩ := h1
  refine ⟨(u⁻¹ : Sˣ).1, ?_, ?_⟩
  · rw [← map_mul, Units.mul_inv, map_one]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
