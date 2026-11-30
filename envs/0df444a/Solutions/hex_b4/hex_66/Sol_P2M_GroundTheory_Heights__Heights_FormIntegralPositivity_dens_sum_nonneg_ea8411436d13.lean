-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:51.384135+00:00
-- url     : https://prove2.me/submissions/c53efb68-5c1d-46b1-8848-36dcf287c112

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Theorems.hex_14.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7d.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_contDiffOn_fsLogReg_1721299e7b32
import Theorems.hex_39.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_add_log_0720d50c2495
import Theorems.hex_08.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_log_dualNorm_eq_818304009a5a
import Theorems.hex_1a.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_regMat_mulVec_ne_zero_94fc18949b0a
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.FormIntegralPositivity
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.FormIntegralPositivity
theorem _root_.solution (hD : SheetLogNormDens.Statement) (h : HermNorm n) (u' : Fin n → ℂ) {ε : ℝ}
    (hε : 0 < ε) {e : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    {x : Fin n → ℂ} {s : (Fin (e + 1) → ℂ) → Fin n → ℂ} (hs : IsSheetAt J A x s) (hx : x ≠ 0) :
    0 ≤ maDens (fun k => vecCons (fsLogReg h u' ε) (fun _ z => Real.log (h.dualNorm z)) k ∘ s) (A *ᵥ x) +
      maDens (fun k => (fun (_ : Fin (e + 1)) z => Real.log (h.dualNorm z)) k ∘ s) (A *ᵥ x) := by
  have hO : IsOpen {z : Fin n → ℂ | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hL : ContDiffAt ℝ 2 (fun z => Real.log (h.dualNorm z)) x :=
    ((contDiffOn_log_dualNorm h).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hb : ContDiffAt ℝ 2 (fsLogReg h u' ε) x :=
    ((FubiniStudyLogRegularization.contDiffOn_fsLogReg h u' hε).contDiffAt (hO.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hΨ : (fun (_ : Fin (e + 1)) z => Real.log (h.dualNorm z)) =
      vecCons (fun z => Real.log (h.dualNorm z)) (fun _ z => Real.log (h.dualNorm z)) := by
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
  rw [hΨ, ← maDens_cons_add hs _ _ _ hb hL]
  let T : Fin (e + 1) → Matrix (Fin (n + 1)) (Fin n) ℂ :=
    vecCons (FubiniStudyLogRegularization.regMat h u' ε) fun _ => FubiniStudyLogRegularization.regMat h 0 1
  have hpot : (fun k => vecCons (fun z => fsLogReg h u' ε z + Real.log (h.dualNorm z))
      (fun _ z => Real.log (h.dualNorm z)) k ∘ s) =
      fun k => (fun z => Real.log √(∑ i, ‖(T k *ᵥ z) i‖ ^ 2)) ∘ s := by
    funext k y
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · simp only [Function.comp_apply, cons_val_zero, T]
      exact FubiniStudyLogRegularization.fsLogReg_add_log h u' hε _
    · simp only [Function.comp_apply, cons_val_succ, T]
      exact FubiniStudyLogRegularization.log_dualNorm_eq h _
  rw [hpot]
  refine hD n (e + 1) (n + 1) J A x s T hs fun k => ?_
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · exact FubiniStudyLogRegularization.regMat_mulVec_ne_zero h u' hε hx
  · exact FubiniStudyLogRegularization.regMat_mulVec_ne_zero h 0 one_pos hx
end GroundTheory.Heights₂.Heights.FormIntegralPositivity
