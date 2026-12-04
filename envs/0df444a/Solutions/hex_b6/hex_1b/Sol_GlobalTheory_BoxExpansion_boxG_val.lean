-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.boxG_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:30.812051+00:00
-- url     : https://prove2.me/submissions/f8775ea5-bf3f-434d-a8d5-ead9e07b6195

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_05.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_prod
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {X X' Y Y' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxExpansion
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] {LG : LB G.left} {LG' : LB G'.left} {pG : IsPowGrp G' G j}
    {w : LB.Iso LG' (boxLB LG pG.pr)} {k : ℕ} {σ' : H0 LG' k} {σ : Fin j → H0 LG k} (H : IsBoxSecG pG w k σ' σ)
    (q : Z ⟶ G'.left) (y : Z) {J J'} (hJ : Good LG y J) (hJ' : Good LG' y J') :
    (bw w q y (fun i => J (q ≫ (pG.pr i).left)) (J' q) ^ k).val * sval σ' q y J' =
      ∏ i, sval (σ i) (q ≫ (pG.pr i).left) y J := by
  have mL : q y ∈ (LB.div (boxLB LG pG.pr) LG').U (fun i => J (q ≫ (pG.pr i).left), J' q) :=
    ⟨Set.mem_iInter.2 fun i => hJ (q ≫ (pG.pr i).left), hJ' q⟩
  have Sg := congrArg (gs q y ((LB.div (boxLB LG pG.pr) LG').U (fun i => J (q ≫ (pG.pr i).left), J' q)))
    (H (fun i => J (q ≫ (pG.pr i).left)) (J' q))
  rw [gs_mul _ y _ mL, gs_unit _ y _ mL, map_pow] at Sg
  rw [sval_of σ' q y J' (fun _ => J' q) (fun _ => by rw [Category.comp_id])]
  refine (congrArg₂ (· * ·) rfl (gs_res q y (boxG_le_b pG _ _) mL _).symm).trans
    (Sg.trans ((gs_prod _ y _ mL _ _).trans (Finset.prod_congr rfl fun i _ => ?_)))
  rw [sval_of (σ i) _ y J (fun _ => J (q ≫ (pG.pr i).left)) (fun _ => by rw [Category.comp_id])]
  exact (gs_res q y (boxG_le_c pG _ _ i) mL _).trans
    (gs_pull q (pG.pr i).left y _ (boxG_le_c pG _ _ i mL) _)
end GlobalTheory.BoxExpansion
