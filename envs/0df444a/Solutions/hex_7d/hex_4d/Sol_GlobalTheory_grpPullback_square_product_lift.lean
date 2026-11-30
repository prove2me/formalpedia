-- Prove2me | solution 1 for GlobalTheory.grpPullback_square_product_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:46.732798+00:00
-- url     : https://prove2.me/submissions/e1bac0cb-83b3-448a-9297-019865107add

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GrpPullbackSquareProductLift
import Theorems.hex_fc.hex_d1.Thm_GlobalTheory_adjPair2_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {σ : S' ⟶ S} {φ : G'.left ⟶ G.left} (gp : IsGrpPullback G' G σ φ)
omit [IsCommMonObj G] [IsCommMonObj G']
namespace GlobalTheory
theorem _root_.solution {φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left} (sq : IsSquare φ φ₂) (f f' : G' ⟶ G') {T : Over S'}
    (a b : T ⟶ G') {U : Type} [CommGroup U] (h : (T.left ⟶ (G ⊗ G).left) → U) :
    ∏ i : Fin 2, h ((lift a b).left ≫ ![(lift (fst G' G' ≫ f) (snd G' G')).left ≫ φ₂,
      (lift (fst G' G') (snd G' G' ≫ f')).left ≫ φ₂] i) ^ (![1, -1] : Fin 2 → ℤ) i =
      h (adjPair2 gp (a ≫ f) b) * (h (adjPair2 gp a (b ≫ f')))⁻¹ := by
  have e₀ : lift a b ≫ lift (fst G' G' ≫ f) (snd G' G') = lift (a ≫ f) b := by simp [comp_lift]
  have e₁ : lift a b ≫ lift (fst G' G') (snd G' G' ≫ f') = lift a (b ≫ f') := by simp [comp_lift]
  rw [Fin.prod_univ_two, ← adjPair2_eq gp sq, ← adjPair2_eq gp sq, ← e₀, ← e₁, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc]
  show _ ^ (1 : ℤ) * _ ^ (-1 : ℤ) = _
  rw [zpow_one, zpow_neg_one]; rfl
end GlobalTheory
