-- Prove2me | solution 1 for GlobalTheory.T.germ_torsion_lift_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:02.782357+00:00
-- url     : https://prove2.me/submissions/38808034-2383-4051-a188-840dec515a10

import Mathlib
import Definitions.hex_35.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompat
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointCompositionStatement
import Definitions.hex_98.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompatStatement
import Theorems.hex_5d.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Coc_JetPts_main
import Theorems.hex_29.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Coc_TestPair_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (X0 : Scheme.{0}) (t : SAB H X0) (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d) (w : Fin d → k) (m : ℕ) (y : Tm x p ⟶ t.G), y = homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p → rQ t.G x p (g.x m) ≫ (lift (fst (Tm x p) t.G ≫ y) (snd (Tm x p) t.G)).left = (homAt x (jq w p m)).left ≫ (lift (jptG t x d g.x (p + m + 1) (0 : Fin 2)) (jptG t x d g.x (p + m + 1) (1 : Fin 2))).left := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Coc.TestPair.main | exact GlobalTheory.CompanionTheory.Ar.Coc.TestPair.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Coc.TestPair.main <;> assumption)
end _root_.GlobalTheory.T
