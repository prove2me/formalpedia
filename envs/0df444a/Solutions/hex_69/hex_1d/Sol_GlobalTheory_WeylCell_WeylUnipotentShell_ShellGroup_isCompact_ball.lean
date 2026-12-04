-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.isCompact_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:44.741908+00:00
-- url     : https://prove2.me/submissions/51852b6d-d5ef-4412-a7e1-c7ae3a7bcae3

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_d8.hex_77.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_ball_eq_preimage
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_ne_zero_of_unramInv
import Theorems.hex_9c.hex_fd.Thm_GlobalTheory_LFun_IntPtsUnitary_isCompact_intL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) (j : ℤ) :
    IsCompact {x : L | Valued.v x ≤ WithZero.exp j} := by
  rw [ball_eq_preimage h]
  have hc := GlobalTheory.LFun.IntPtsUnitary.isCompact_intL h
  have e : (fun x => ϖ ^ j * x) ⁻¹' (intL L : Set L) = (Homeomorph.mulLeft₀ (ϖ ^ j)
      (zpow_ne_zero j (ne_zero_of_unramInv h))) ⁻¹' (intL L : Set L) := rfl
  rw [e, Homeomorph.isCompact_preimage]
  exact hc
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
