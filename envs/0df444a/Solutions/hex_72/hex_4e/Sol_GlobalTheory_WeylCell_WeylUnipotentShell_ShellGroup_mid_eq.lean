-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.mid_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:13.343582+00:00
-- url     : https://prove2.me/submissions/636c2347-27f8-4011-b16e-e7d2d81d2943

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_91.hex_44.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_inv_mid
import Theorems.hex_e1.hex_74.Thm_GlobalTheory_UnipShiftU_unipB_inv_apply_succ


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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {a m a' : Fin n} {σ : L →+* L}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
theorem _root_.solution (hma : a'.val = m.val + 1) (ha'rev : a'.rev = a) (hmrev : m.rev = m) {X : GL (Fin n) L}
    (hX : X ∈ GU σ n) (hB : InBlock a a' X) :
    (X : Matrix (Fin n) (Fin n) L) m a' = -σ ((X : Matrix (Fin n) (Fin n) L) a m) := by
  have e := GlobalTheory.UnipShiftU.unipB_inv_apply_succ hB.1 hma
  rw [inv_mid ha'rev hmrev hX] at e
  rw [e, neg_neg]
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
