-- Prove2me | solution 2 for GlobalTheory.UnboxQk.exists_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:16.985363+00:00
-- url     : https://prove2.me/submissions/efde40de-b9ae-4755-82c0-bf5bbe4e7b21

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpBijFOfAdmissibleBase
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsBoxQkToA
import Theorems.hex_c7.hex_60.Thm_GlobalTheory_UnboxQk_xe_position_self
import Theorems.hex_a0.hex_4d.Thm_GlobalTheory_UnboxQk_position_add
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_UnboxQk_position_zero
import Theorems.hex_27.hex_15.Thm_GlobalTheory_UnboxQk_exists_gt_at
import Theorems.hex_e5.hex_9c.Thm_GlobalTheory_UnboxQk_prod_th_factor
import Theorems.hex_43.hex_7a.Thm_GlobalTheory_BoxQk_th_box
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_43.hex_fb.Thm_P2M_GlobalTheory_BoxQk_omL_one__a4c0704d5ad7
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnboxQk
open GlobalTheory.BoxFamily GlobalTheory.BoxQk GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι}
  {J' : ((TF (R := R) F).left ⟶ D'.P.A.left) → D'.P.L.ι} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ
include hJ'
namespace GlobalTheory.UnboxQk
theorem _root_.solution (hG : GlobalFnsSt) (g' : GtPtF D' F) (i : Fin j) :
    ∃ g : GtPtF D F, g.b = g'.b ≫ pD.pw.pr i ∧ ∀ χ, charVal g χ y J =
      omL pD y J J' (cP D' _ (intersection_update_fsHerm_neg_one pD i χ)) g'.b * charVal g' (intersection_update_fsHerm_neg_one pD i χ) y J' := by
  refine exists_gt_at hJ _ _ ?_ fun χ χ' => ?_
  · rw [position_zero, cPoint_zero, omL_one', charVal_zero g' hJ', _root_.one_mul]
  · have e := th_box pD hJ hJ' hG (cP D' _ (intersection_update_fsHerm_neg_one pD i χ)) (cP D' _ (intersection_update_fsHerm_neg_one pD i χ')) g'.b
    rw [prod_th_factor pD hJ, cPoint_pr, xe_position_self, ← cPoint_add, ← position_add] at e
    have e₂ := charVal_add g' hJ' (intersection_update_fsHerm_neg_one pD i χ) (intersection_update_fsHerm_neg_one pD i χ')
    rw [← position_add] at e₂
    have a₁ := congrArg Additive.ofMul e
    have a₂ := congrArg Additive.ofMul e₂
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at a₁ a₂ ⊢
    linear_combination (norm := abel) a₂ - a₁
end GlobalTheory.UnboxQk
