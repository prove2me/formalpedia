-- Prove2me | solution 1 for GlobalTheory.T.exists_symmetric_lift_odd_order_localRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:16.493028+00:00
-- url     : https://prove2.me/submissions/6fd0cbc4-8397-479c-94b1-cb765df67353

import Mathlib
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRing
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Theorems.hex_44.hex_16.Thm_GlobalTheory_SymLiftConst_exists_symLift_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsLocalRing V] (t : SAB H (Sp V)), Function.Surjective (t.G ⊗ t.G).hom.appTop.hom → ∀ (k : ℕ), Odd k → ∀ a : baseOver (Sp V) ⟶ t.G, a ^ k = 1 → ∃ U : ThetaGrp t.G t.PP.L (k : ℤ) (baseOver (Sp V)), SymLift t.G t.PP.L (k : ℤ) k a U := by
  first | exact @GlobalTheory.SymLiftConst.exists_symLift_local | exact GlobalTheory.SymLiftConst.exists_symLift_local | (intros; apply GlobalTheory.SymLiftConst.exists_symLift_local <;> assumption)
end _root_.GlobalTheory.T
