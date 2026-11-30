-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.free_of_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:19.564884+00:00
-- url     : https://prove2.me/submissions/0fe474c6-12b6-4c9c-9841-abf2c29608c5

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal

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
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
variable {A N : Type} [CommRing A] [IsLocalRing A] [AddCommGroup N] [Module A N]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
theorem _root_.solution [Module.Free A N] [Module.Finite A N] {M C : Submodule A N} (h : IsCompl M C) :
    Module.Free A M ∧ Module.Finite A M := by
  have hs : Function.Surjective (Submodule.projectionOnto M C h) := Submodule.projectionOnto_surjective h
  have : Module.Finite A M := Module.Finite.of_surjective _ hs
  have : Module.Projective A M := Module.Projective.of_split M.subtype (Submodule.projectionOnto M C h)
    (LinearMap.ext fun x => Submodule.projectionOnto_apply_left h x)
  exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
