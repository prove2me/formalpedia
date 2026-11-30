-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptStalk.labelEmb_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:27.59283+00:00
-- url     : https://prove2.me/submissions/317da43f-9389-4b3d-a454-9860decbb410

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Definitions.hex_4c.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelConstantsExtension
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
theorem _root_.solution (τ : CMType H) : labelEmb c (.inl τ) = tauIn c τ.1 := rfl
end GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
