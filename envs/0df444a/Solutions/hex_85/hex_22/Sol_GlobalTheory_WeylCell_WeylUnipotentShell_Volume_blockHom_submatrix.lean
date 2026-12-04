-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.Volume.blockHom_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:43.045637+00:00
-- url     : https://prove2.me/submissions/1ad4680d-3f66-4961-afc9-59cae64ef704

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary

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
variable {L : Type} [Field L] {n m : ℕ}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.Volume
theorem _root_.solution (e : Fin m ↪ Fin n) (M : Matrix (Fin n) (Fin n) L)
    (hM : ∀ i j, ((∀ a, i ≠ e a) ∨ ∀ a, j ≠ e a) → M i j = (1 : Matrix (Fin n) (Fin n) L) i j) :
    blockHom e (M.submatrix e e) = M := by
  ext i j
  rcases cases_range e i j with ⟨a, b, rfl, rfl⟩ | h
  · rw [blockHom_apply]; rfl
  · rw [blockHom_out e _ h, hM i j h]
end GlobalTheory.WeylCell.WeylUnipotentShell.Volume
