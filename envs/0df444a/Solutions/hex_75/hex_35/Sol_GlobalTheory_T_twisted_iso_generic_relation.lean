-- Prove2me | solution 1 for GlobalTheory.T.twisted_iso_generic_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:36.903411+00:00
-- url     : https://prove2.me/submissions/c947b060-31d2-43b9-b46a-d28be07b5784

import Mathlib
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelation
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_8f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelationStatement
import Theorems.hex_e3.hex_a3.Thm_GlobalTheory_ShFam_GalCarry_Tw_exists_genRel
import Theorems.hex_23.hex_68.Thm_GlobalTheory_TranslMove_exists_genRel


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X), (∀ (K : Type) [Field K] [IsAlgClosed K] (p : Sp K ⟶ C.Y.X), T.PtRel C C' p (p ≫ φ.hom)) → ∃ (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ), T.GenRel C C' φ ψ t₀ := by
  first | exact @GlobalTheory.ShFam.GalCarry.Tw.exists_genRel | exact GlobalTheory.ShFam.GalCarry.Tw.exists_genRel | (intros; apply GlobalTheory.ShFam.GalCarry.Tw.exists_genRel <;> assumption)
end _root_.GlobalTheory.T
