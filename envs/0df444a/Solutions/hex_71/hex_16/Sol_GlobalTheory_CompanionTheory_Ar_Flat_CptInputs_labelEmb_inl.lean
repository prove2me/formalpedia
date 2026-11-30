-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.labelEmb_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:16:52.301077+00:00
-- url     : https://prove2.me/submissions/ba9f314f-5c4d-44f8-80ed-32b156eac621

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
    (τ : CMType H) : labelEmb c (.inl τ) = tauIn c τ.1 := rfl
end GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
