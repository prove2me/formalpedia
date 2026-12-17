-- Prove2me | solution 1 for GlobalTheory.T.flag_torus_point_relation_converse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:29:33.748427+00:00
-- url     : https://prove2.me/submissions/994268cc-a604-48dd-889c-bb8f57578e96

import Mathlib
import Definitions.hex_63.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusPointRelationConverse
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusPointRelationConverseStatement
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_ShFam_GalCarry_RelBwd_existsUnique_source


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (σ : c.F →+* ℂ) (N : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ N) (Φ : FlagTor Z e U) (K : Type) [Field K] [IsAlgClosed K] (i' : U.Comp) (p' : Sp K ⟶ (Φ.C i').Y.X), ∃! q : Σ i : U.Comp, (Sp K ⟶ (Φ.C i).Y.X), T.PtRel (Φ.C q.1) (Φ.C i') q.2 p' := by
  first | exact @GlobalTheory.ShFam.GalCarry.RelBwd.existsUnique_source | exact GlobalTheory.ShFam.GalCarry.RelBwd.existsUnique_source | (intros; apply GlobalTheory.ShFam.GalCarry.RelBwd.existsUnique_source <;> assumption)
end _root_.GlobalTheory.T
