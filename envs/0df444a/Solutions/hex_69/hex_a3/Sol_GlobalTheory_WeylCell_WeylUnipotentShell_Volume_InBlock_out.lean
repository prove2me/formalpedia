-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.Volume.InBlock.out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:29.670653+00:00
-- url     : https://prove2.me/submissions/e4aa51cd-57e4-4978-b1b0-dffa9eabbe15

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
import Theorems.hex_1a.hex_91.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_out
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
namespace InBlock
theorem _root_.solution {σ : L →+* L} {A : Fin n} (hA : A.rev.val = A.val + 2) {u : GU σ n} (hu : InBlock A u) (i j : Fin n)
    (h : (∀ a, i ≠ three A hA a) ∨ ∀ a, j ≠ three A hA a) :
    ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = (1 : Matrix (Fin n) (Fin n) L) i j := by
  rw [three_out, three_out] at h
  rcases lt_trichotomy i j with e | rfl | e
  · rw [Matrix.one_apply_ne e.ne]
    refine hu.2 i j e ?_
    rcases h with (h | h) | h | h
    exacts [Or.inl h, Or.inr (h.trans e), Or.inl (e.trans h), Or.inr h]
  · rw [Matrix.one_apply_eq, hu.1.2]
  · rw [Matrix.one_apply_ne e.ne', hu.1.1 i j e]
end InBlock
end GlobalTheory.WeylCell.WeylUnipotentShell.Volume
