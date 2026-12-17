-- Prove2me | solution 1 for GlobalTheory.T.generic_relation_unit_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:39:13.127521+00:00
-- url     : https://prove2.me/submissions/b7e8eb0b-2461-437a-b0ed-682b215b37c3

import Mathlib
import Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetric
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_7c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetricStatement
import Theorems.hex_bb.hex_72.Thm_GlobalTheory_ShFam_GalCarry_Tw_locRel_of_genRel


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X) (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ), T.GenRel C C' φ ψ t₀ → T.LocRel C C' φ ψ t₀ := by
  first | exact @GlobalTheory.ShFam.GalCarry.Tw.locRel_of_genRel | exact GlobalTheory.ShFam.GalCarry.Tw.locRel_of_genRel | (intros; apply GlobalTheory.ShFam.GalCarry.Tw.locRel_of_genRel <;> assumption)
end _root_.GlobalTheory.T
