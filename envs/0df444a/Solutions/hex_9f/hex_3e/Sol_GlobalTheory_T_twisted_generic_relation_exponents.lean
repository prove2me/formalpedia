-- Prove2me | solution 1 for GlobalTheory.T.twisted_generic_relation_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:55:25.982557+00:00
-- url     : https://prove2.me/submissions/cc7081d4-8d45-4145-a39c-29cbe6b329bb

import Mathlib
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationExponents
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_4f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationExponentsStatement
import Theorems.hex_c5.hex_d4.Thm_GlobalTheory_ShFam_GalCarry_divIso_divOf_of_locRel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X) (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ) (n n' : Letter Dw → ℤ), TriEqn C → T.LocRel C C' φ ψ t₀ → C.Y.dim = C'.Y.dim → (∀ z, n' (T.letter z) = n z) → DivIso (divOf C n') (divOf C' n) φ ψ (prodPow t₀ n) := by
  first | exact @GlobalTheory.ShFam.GalCarry.divIso_divOf_of_locRel | exact GlobalTheory.ShFam.GalCarry.divIso_divOf_of_locRel | (intros; apply GlobalTheory.ShFam.GalCarry.divIso_divOf_of_locRel <;> assumption)
end _root_.GlobalTheory.T
