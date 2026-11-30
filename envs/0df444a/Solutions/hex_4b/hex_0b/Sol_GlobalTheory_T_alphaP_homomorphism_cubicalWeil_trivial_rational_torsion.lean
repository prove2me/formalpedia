-- Prove2me | solution 1 for GlobalTheory.T.alphaP_homomorphism_cubicalWeil_trivial_rational_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:17:04.276423+00:00
-- url     : https://prove2.me/submissions/954d4ce0-81b6-47b7-85f2-5f1ca8c0811a

import Mathlib
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTors
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_6e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTorsStatement
import Theorems.hex_54.hex_f1.Thm_GlobalTheory_AlphaPair_cubWeil_alpha_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (S : Scheme.{0}) (s : Sp Ω ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G] (L : RigLB G) (c : CubicalStr G L) (g : Fam s G), IsAlpha p s G g → ∀ x : overAt s Ω ⟶ G, x ^ p = 1 → ∀ (A : Type) [CommRing A] [Algebra Ω A] (a : A), a ^ p = 0 → CubWeil c p (g A a) (homAt s (Algebra.ofId Ω A) ≫ x) 1 := by
  first | exact @GlobalTheory.AlphaPair.cubWeil_alpha_rational | exact GlobalTheory.AlphaPair.cubWeil_alpha_rational | (intros; apply GlobalTheory.AlphaPair.cubWeil_alpha_rational <;> assumption)
end _root_.GlobalTheory.T
