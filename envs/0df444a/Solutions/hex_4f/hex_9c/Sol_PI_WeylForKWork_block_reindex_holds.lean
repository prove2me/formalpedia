-- Prove2me | solution 1 for PI.WeylForKWork.block_reindex_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:02:47.198484+00:00
-- url     : https://prove2.me/submissions/b0aa0736-b29e-427d-9f0d-2d5912fc4483

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_c3.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Blocks
import Theorems.hex_60.hex_03.Thm_PI_WeylForKWork_plusBlock_eq_blockReindex
import Theorems.hex_28.hex_8e.Thm_PI_WeylForKWork_minusBlock_eq_blockReindex
import Theorems.hex_a3.hex_d6.Thm_PI_WeylForKWork_blockReindex_mem_unitaryCentralizer_iff
import Theorems.hex_e5.hex_2b.Thm_PI_WeylForKWork_mem_unitaryCentralizer_allPos_iff
import Theorems.hex_57.hex_54.Thm_PI_WeylForKWork_fromBlocks_diagonal_mem_unitaryGroup_iff
import Theorems.hex_db.hex_3c.Thm_PI_WeylForKWork_plusBlock_one
import Theorems.hex_44.hex_cf.Thm_PI_WeylForKWork_minusBlock_one
import Theorems.hex_9a.hex_53.Thm_PI_WeylForKWork_plusBlock_mul
import Theorems.hex_4c.hex_ce.Thm_PI_WeylForKWork_minusBlock_mul
import Theorems.hex_be.hex_10.Thm_PI_WeylForKWork_continuous_plusBlock
import Theorems.hex_af.hex_89.Thm_PI_WeylForKWork_continuous_minusBlock
import Theorems.hex_3b.hex_cb.Thm_PI_WeylForKWork_plusBlock_mem_unitaryCentralizer
import Theorems.hex_e8.hex_6c.Thm_PI_WeylForKWork_minusBlock_mem_unitaryCentralizer
import Theorems.hex_57.hex_dc.Thm_PI_WeylForKWork_isUnitaryRepOn_comp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix
variable {N : ℕ}
namespace PI.WeylForKWork
theorem _root_.solution : Blocks := by
  intro N ε
  refine ⟨fun h hh => plusBlock_mem_unitaryCentralizer ε h hh, fun h hh => minusBlock_mem_unitaryCentralizer ε h hh, fun h h' => ?_,
    fun g hg => ?_, fun H _ _ σ hσ => ?_⟩
  · rw [plusBlock_eq_blockReindex, minusBlock_eq_blockReindex, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  · obtain ⟨M, rfl⟩ := (blR ε).surjective g
    rw [blockReindex_mem_unitaryCentralizer_iff] at hg
    obtain ⟨hU, hC⟩ := hg
    have hM := Matrix.fromBlocks_toBlocks M
    set A := M.toBlocks₁₁
    set B := M.toBlocks₁₂
    set C := M.toBlocks₂₁
    set D := M.toBlocks₂₂
    rw [← hM, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hC
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul] at hC
    have hB : B = 0 := by
      ext i j
      have h := congr_fun (congr_fun hC.2.1 i) j
      simp only [Matrix.neg_apply] at h
      simp only [Matrix.zero_apply]
      linear_combination (-1 / 2 : ℂ) * h
    have hC0 : C = 0 := by
      ext i j
      have h := congr_fun (congr_fun hC.2.2.1 i) j
      simp only [Matrix.neg_apply] at h
      simp only [Matrix.zero_apply]
      linear_combination (1 / 2 : ℂ) * h
    rw [← hM, hB, hC0, fromBlocks_diagonal_mem_unitaryGroup_iff] at hU
    refine ⟨A, (mem_unitaryCentralizer_allPos_iff _ A).2 hU.1, D, (mem_unitaryCentralizer_allPos_iff _ D).2 hU.2, ?_⟩
    rw [plusBlock_eq_blockReindex, minusBlock_eq_blockReindex, ← map_mul, Matrix.fromBlocks_multiply, ← hM, hB, hC0]
    congr 1
    simp
  · exact ⟨isUnitaryRepOn_comp ε σ (iPl ε) (plusBlock_one ε) (plusBlock_mul ε) (plusBlock_mem_unitaryCentralizer ε) (continuous_plusBlock ε) hσ,
      isUnitaryRepOn_comp ε σ (iMi ε) (minusBlock_one ε) (minusBlock_mul ε) (minusBlock_mem_unitaryCentralizer ε) (continuous_minusBlock ε) hσ⟩
end PI.WeylForKWork
