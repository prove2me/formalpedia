-- Prove2me | solution 1 for GlobalTheory.PowUnif.gm_box_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:51:43.744714+00:00
-- url     : https://prove2.me/submissions/95a310e5-0665-4365-af29-1857f1ab39ac

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Theorems.hex_56.hex_b3.Thm_GlobalTheory_BoxSymmetry_gm_boxGen
import Theorems.hex_73.hex_8d.Thm_GlobalTheory_UnifPullRig_gm_res_pull
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}
namespace GlobalTheory.PowUnif
theorem _root_.solution {X X' Y Y' Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (F : Fin j → (X' ⟶ X))
    {φ : Fin j → K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X')} {ε : K → ℤ} (ρ : Fin j → (Y' ⟶ Y))
    (hψ : ∀ i k, φ' k ≫ F i = ρ i ≫ φ i k) (t : ∀ i, LB.Gen (LB.LinComb L (φ i) ε)) (r : Z ⟶ Y') (z : Z)
    (jj : K → Fin j → L.ι) (h : r z ∈ LB.wchart (LB.LinComb L F (fun _ => 1)) φ' jj) :
    gm r z (LB.wchart (LB.LinComb L F (fun _ => 1)) φ' jj)
      ((GeneratorPullback.boxGen L F φ' ε (fun i => GeneratorPullback.pullAlong L (F i) (ρ i) (φ i) ε φ' (hψ i) (t i))).s jj) =
      ∏ i, gm (r ≫ ρ i) z (LB.wchart L (φ i) (fun k => jj k i)) ((t i).s (fun k => jj k i)) := by
  refine (GlobalTheory.BoxSymmetry.gm_boxGen L F φ' ε _ r z jj h).trans (Finset.prod_congr rfl fun i _ => ?_)
  have hz : r z ∈ (L.pull (F i)).wchart φ' (fun k _ => jj k i) :=
    Set.mem_iInter.2 fun k => mem_pull.2 (LB.wchart_le L F (jj k) i (Set.mem_iInter.1 h k))
  exact gm_res_pull r (ρ i) z _ hz _
end GlobalTheory.PowUnif
