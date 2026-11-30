-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_one_mem_chartLatNm_f327c3ee5308
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:26.83977+00:00
-- url     : https://prove2.me/submissions/54597c1b-0a81-44be-83a0-e8ab56e70772

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution : (1 : FnField) ∈ chartLatNm (ι := GlobalTheory (Fin 2)) y (fun _ => ((1 * 2 : ℕ) : ℤ)) 1 := by
  intro c hc
  have hmem : ∀ x ∈ chartRingZ y c, x ∈ integralClosure (chartRingZ y c) FnField :=
    fun x hx => isIntegral_algebraMap (R := chartRingZ y c) (A := FnField) (x := ⟨x, hx⟩)
  apply hmem
  rw [one_mul, Fintype.prod_unique]
  have hq : ∀ p : (Σ k, GlobalTheory (Fin 2) k), y p / y ⟨p.1, c p.1⟩ ∈ chartRingZ y c :=
    fun p => Algebra.subset_adjoin ⟨p, rfl⟩
  have hc0 := hq ⟨(), 0⟩
  simp only [y_zero] at hc0
  obtain h | h : c default = 0 ∨ c default = 1 := by
    rcases Fin.exists_fin_two.mp ⟨c default, rfl⟩ with h | h <;> simp_all
  · rw [h, y_zero, one_zpow]
    exact one_mem _
  · have e : y ⟨default, c default⟩ ^ (-((1 : ℕ) * ((1 * 2 : ℕ) : ℤ))) = (1 / y ⟨(), c ()⟩) ^ 2 := by
      simp [zpow_neg, h]
    rw [e]
    exact pow_mem hc0 2
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
