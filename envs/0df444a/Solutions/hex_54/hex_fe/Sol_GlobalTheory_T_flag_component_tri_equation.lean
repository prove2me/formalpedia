-- Prove2me | solution 1 for GlobalTheory.T.flag_component_tri_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:07.345688+00:00
-- url     : https://prove2.me/submissions/dedb3218-589c-4319-a20f-8ded4e29302c

import Mathlib
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquation
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquationStatement
import Theorems.hex_d9.hex_a3.Thm_GlobalTheory_ShFam_GalCarry_triEqn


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (F : Type) [Field F] (e : F ≃+* c.F) (Y : FlagCpt Z e), TriEqn Y := by
  first | exact @GlobalTheory.ShFam.GalCarry.triEqn | exact GlobalTheory.ShFam.GalCarry.triEqn | (intros; apply GlobalTheory.ShFam.GalCarry.triEqn <;> assumption)
end _root_.GlobalTheory.T
