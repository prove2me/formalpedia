-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.defect_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:46.793644+00:00
-- url     : https://prove2.me/submissions/d19df51d-0e31-41d3-88aa-039e48e44c47

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_8e.hex_0e.Thm_GlobalTheory_RowLaw_CvEnd_coeff_mvExp_weight_one
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_RowLaw_CvEnd_coeff_dz
import Theorems.hex_35.hex_e2.Thm_GlobalTheory_RowLaw_CvEnd_weight_em
import Theorems.hex_e7.hex_1b.Thm_GlobalTheory_RowLaw_CvEnd_sg_eq
import Theorems.hex_4a.hex_1c.Thm_GlobalTheory_RowLaw_CvEnd_subst_sum_smul
import Theorems.hex_37.hex_63.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_const
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_RowLaw_CvEnd_one_le_weightedOrder_expMulLog
import Theorems.hex_4f.hex_85.Thm_GlobalTheory_RowLaw_CvEnd_hAt_ord
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_RowLaw_CvEnd_gp_const
import Theorems.hex_cb.hex_ed.Thm_GlobalTheory_RowLaw_CvEnd_gp_ord
import Theorems.hex_eb.hex_3a.Thm_GlobalTheory_RowLaw_CvEnd_dz_left
import Theorems.hex_3a.hex_a8.Thm_GlobalTheory_RowLaw_CvEnd_dz_right
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.CvEnd
theorem _root_.solution (H : RLaw X V) {M M' : Matrix κ κ C} (hE : IsEnd X V M M') {v : κ → C} (hv : ∀ i, V.Ge 0 (v i)) :
    IntS V (subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) (X.sg v) - X.sg (M'.mulVec v)) := by
  have hX : ∀ i : κ, constantCoeff (MvPowerSeries.X i : MvPowerSeries κ C) = 0 := fun i => constantCoeff_X i
  have hS := hasSubst_of_constantCoeff_zero (matrixEnd_const H M hX)
  set G := hAt X (endP X M (gp C κ (0 : Fin 2))) (gp C κ 1) - hAt X (gp C κ 0) (endP X M' (gp C κ 1)) with hG
  have hG1 : G ∈ ordGe C (wz κ) 1 :=
    Submodule.sub_mem _ (hAt_ord H (matrixEnd_const H M (gp_const _)) (gp_const _) gp_ord)
      (hAt_ord H (gp_const _) (matrixEnd_const H M' (gp_const _)) (one_le_weightedOrder_expMulLog H M' (gp_const _) gp_ord))
  have key : subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) (X.sg v) - X.sg (M'.mulVec v) =
      -∑ i, v i • dz i G := by
    rw [sg_eq, sg_eq, ← coe_substAlgHom hS, map_neg, coe_substAlgHom hS, subst_sum_smul hS]
    simp only [hG, map_sub, dz_left H, dz_right H, smul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
    ring
  rw [key]
  intro μ
  rw [map_neg, map_sum]
  refine (VF.Ge.sum fun i _ => ?_).neg
  rw [coeff_smul, coeff_dz, ← coeff_mvExp_weight_one hG1 _ (weight_em i μ)]
  exact (hv i).mul_int (hE.2.2 _)
end GlobalTheory.RowLaw.CvEnd
