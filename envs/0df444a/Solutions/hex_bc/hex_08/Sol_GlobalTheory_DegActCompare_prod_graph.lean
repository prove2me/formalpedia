-- Prove2me | solution 1 for GlobalTheory.DegActCompare.prod_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:50.136359+00:00
-- url     : https://prove2.me/submissions/fcce45bd-8bdc-4b58-a42a-7637b8d154f0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O] {D : DegPre R} [Module O D.X]
namespace GlobalTheory.DegActCompare
theorem _root_.solution (f : D.P.A ⟶ D.P.A) {U : Type} [CommGroup U] (h : (D.P.A.left ⟶ D.P.A.left) → U) :
    ∏ i, h (TorusGraphMaps.graphφ D.P.A f i) ^ TorusGraphMaps.graphε i =
      h (padd D.P.A (𝟙 _) f).left * (h (𝟙 _))⁻¹ * (h f.left)⁻¹ * h (toUnit D.P.A ≫ η[D.P.A]).left * (h (𝟙 _))⁻¹ := by
  rw [Fin.prod_univ_five]
  show h (padd D.P.A (𝟙 _) f).left ^ (1 : ℤ) * h (𝟙 _) ^ (-1 : ℤ) * h f.left ^ (-1 : ℤ) *
    h (toUnit D.P.A ≫ η[D.P.A]).left ^ (1 : ℤ) * h (𝟙 _) ^ (-1 : ℤ) = _
  simp only [zpow_neg, zpow_one]
end GlobalTheory.DegActCompare
