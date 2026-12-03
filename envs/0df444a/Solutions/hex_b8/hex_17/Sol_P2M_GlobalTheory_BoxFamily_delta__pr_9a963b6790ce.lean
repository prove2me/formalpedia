-- Prove2me | solution 1 for P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:50:54.904774+00:00
-- url     : https://prove2.me/submissions/d3980893-769a-4494-8fe9-ac2eb0518d5e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_BoxFamily_trF_pr
import Theorems.hex_f0.hex_75.Thm_GlobalTheory_BoxFamily_xe_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxFamily
theorem _root_.solution (k : ℕ) (α mu : D'.X) (i : Fin j) (a : Fin 4 ⊕ Fin 4) :
    DegPre.deltaφ D' F k α mu a ≫ (pD.pw.pr i).left =
      prB pD F i ≫ DegPre.deltaφ D F k (pD.xe α i) (pD.xe mu i) a := by
  rcases a with a | a
  · refine (famφ_pr pD F (α + k • mu) i a).trans ?_
    rw [xe_shift]; rfl
  · show ((DegPre.trF D' F mu).left ≫ DegPre.famφ D' F α a) ≫ _ =
      prB pD F i ≫ (DegPre.trF D F (pD.xe mu i)).left ≫ DegPre.famφ D F (pD.xe α i) a
    rw [Category.assoc, famφ_pr, ← Category.assoc, trF_pr, Category.assoc]
end GlobalTheory.BoxFamily
