-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.rho_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:00.082287+00:00
-- url     : https://prove2.me/submissions/c3840e37-e92a-44f7-8da8-2e90f184fe95

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Theorems.hex_72.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_lin_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
open Module
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
theorem _root_.solution {f : R →+* S} {B : Germ.FB R d O} {B₂ : Germ.FB S d O} (h : IsMapOf f B B₂) (a : O) :
    rho B₂ a = (rho B a).map f := by
  have : B₂.A.act a = fun i => MvPowerSeries.map f (B.A.act a i) := funext (h.act a)
  rw [rho, this, lin_map]
  rfl
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ
