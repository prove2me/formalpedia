-- Prove2me | solution 1 for GlobalTheory.T.twisted_point_relation_field_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:33:10.539058+00:00
-- url     : https://prove2.me/submissions/e209964e-5235-4d7a-af1b-43a366f3f929

import Mathlib
import Definitions.hex_0b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPointRelationFieldExt
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPointRelationFieldExtStatement
import Theorems.hex_c1.hex_aa.Thm_GlobalTheory_ptRel_map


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (K K' : Type) [Field K] [Field K'] (ν : K →+* K') (p : Sp K ⟶ C.Y.X) (p' : Sp K ⟶ C'.Y.X), T.PtRel C C' p p' → T.PtRel C C' (spMap ν ≫ p) (spMap ν ≫ p') := by
  first | exact @GlobalTheory.ptRel_map | exact GlobalTheory.ptRel_map | (intros; apply GlobalTheory.ptRel_map <;> assumption)
end _root_.GlobalTheory.T
