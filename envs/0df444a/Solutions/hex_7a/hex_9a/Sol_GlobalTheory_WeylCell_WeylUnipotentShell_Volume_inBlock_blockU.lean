-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.Volume.inBlock_blockU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:26.443417+00:00
-- url     : https://prove2.me/submissions/7e6daea3-effc-4203-b24b-b6813621e41f

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
import Theorems.hex_1a.hex_91.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_out
import Theorems.hex_78.hex_2b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockU_val
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory.WeylCell.WeylUnipotentShell.Volume
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.Volume
theorem _root_.solution (σ : L →+* L) (A : Fin n) (hA : A.rev.val = A.val + 2) (u : (borelU σ 3).U) :
    InBlock A (blockU σ A hA u) := by
  obtain ⟨h1, h2⟩ := (mem_borelU_U σ 3 _).1 u.2
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j hij h => ?_⟩
  · rw [blockU_val]
    rcases cases_range (three A hA) i j with ⟨a, b, rfl, rfl⟩ | h
    · rw [blockHom_apply]
      refine h1 a b ?_
      rw [Fin.lt_def] at hij ⊢
      rw [three_val, three_val] at hij
      omega
    · rw [blockHom_out _ _ h, Matrix.one_apply_ne hij.ne']
  · rw [blockU_val]
    by_cases h : ∀ a, i ≠ three A hA a
    · rw [blockHom_out _ _ (Or.inl h), Matrix.one_apply_eq]
    · push_neg at h
      obtain ⟨a, rfl⟩ := h
      rw [blockHom_apply]
      exact h2 a
  · rw [blockU_val, blockHom_out _ _ (h.imp (fun h => (three_out A hA i).2 (Or.inl h))
      fun h => (three_out A hA j).2 (Or.inr h)), Matrix.one_apply_ne hij.ne]
end GlobalTheory.WeylCell.WeylUnipotentShell.Volume
