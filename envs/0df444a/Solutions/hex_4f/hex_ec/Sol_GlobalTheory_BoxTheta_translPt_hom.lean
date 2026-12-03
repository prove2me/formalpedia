-- Prove2me | solution 1 for GlobalTheory.BoxTheta.translPt_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:45:32.70629+00:00
-- url     : https://prove2.me/submissions/fec781aa-bb26-43a3-998a-a8d1c47f789d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection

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
open GlobalTheory GlobalTheory.BoxTheta
variable {S : Scheme.{0}}
namespace GlobalTheory.BoxTheta
theorem _root_.solution {A A' T : Over S} [GrpObj A] [GrpObj A'] (f : A' ⟶ A) [IsMonHom f] (x : T ⟶ A') :
    translPt A' x ≫ f = T ◁ f ≫ translPt A (x ≫ f) := by
  show (fst T A' ≫ x * snd T A') ≫ f = T ◁ f ≫ (fst T A ≫ x ≫ f * snd T A)
  rw [MonObj.mul_comp, MonObj.comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd, Category.assoc]
end GlobalTheory.BoxTheta
