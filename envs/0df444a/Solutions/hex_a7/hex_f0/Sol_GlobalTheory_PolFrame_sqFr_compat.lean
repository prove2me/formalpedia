-- Prove2me | solution 1 for GlobalTheory.PolFrame.sqFr_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:53.553016+00:00
-- url     : https://prove2.me/submissions/d5331978-af05-46a7-b4b3-a9478825ade7

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoords
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_PolFrame_val_linComb
import Theorems.hex_f5.hex_b9.Thm_GlobalTheory_PolFrame_sqEx_sqMaps
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_PolFrame_le_sq_iff
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a4.hex_92.Thm_GlobalTheory_ArchMetricCompare_ex_add_period
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_WeilExp_le_wchart_iff
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.PolFrame
open GlobalTheory.ArchMetricCompare (val_iso val_g_self le_pull_iff val_pull_g ex_add_period)
open GlobalTheory.WeilExp (le_wchart_iff)
variable {X Y : Scheme.{0}}
variable {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left} {g : ℕ} (u : HolUnif B L g)
namespace GlobalTheory.PolFrame
theorem _root_.solution (ε : Fin 4 → ℤ) (i j : Fin 4 → L.ι) (q : (Fin g → ℂ) × (Fin g → ℂ))
    (h : ⊤ ≤ sqEx u q ⁻¹ᵁ ((LB.LinComb L (sqMaps B) ε).U i ⊓ (LB.LinComb L (sqMaps B) ε).U j)) :
    sqFr u ε i q = valAt' (sqEx u q) ((LB.LinComb L (sqMaps B) ε).U i ⊓ (LB.LinComb L (sqMaps B) ε).U j)
      ((LB.LinComb L (sqMaps B) ε).g i j).val * sqFr u ε j q := by
  obtain ⟨hi, hj⟩ := (top_le_preimage_inf _ _ _).1 h
  refine Eq.trans ?_ (congrArg (· * _) (val_linComb L _ ε _ i j h).symm)
  rw [sqFr, sqFr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [sqEx_sqMaps, ← mul_zpow, u.fr_compat (i k) (j k) _
    ((top_le_preimage_inf _ _ _).2 ⟨(le_sq_iff u ε i q).1 hi k, (le_sq_iff u ε j q).1 hj k⟩)]
end GlobalTheory.PolFrame
