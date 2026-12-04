-- Prove2me | solution 1 for GlobalTheory.BoxPhi.line_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:50:18.308151+00:00
-- url     : https://prove2.me/submissions/41b7a19a-538b-4ad9-be98-b8801d7aa7a8

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxPhi
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxPhi
theorem _root_.solution (i : Fin j) (b' : TF (R := R) F ⟶ D'.P.A) (b : TF (R := R) F ⟶ D.P.A) (hb : b' ≫ pD.pw.pr i = b)
    (a : Fin 2) : DegPre.lineφ D' F b' a ≫ (pD.pw.pr i).left = 𝟙 _ ≫ DegPre.lineφ D F b a := by
  have := pD.pw.hom i
  rw [Category.id_comp]
  fin_cases a
  · exact congrArg (fun q : TF (R := R) F ⟶ D.P.A => q.left)
      ((Category.assoc (toUnit _) η[D'.P.A] (pD.pw.pr i)).trans (by rw [IsMonHom.one_hom]))
  · exact congrArg (fun q : TF (R := R) F ⟶ D.P.A => q.left) hb
end GlobalTheory.BoxPhi
