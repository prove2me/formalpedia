-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.mid_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:06.722073+00:00
-- url     : https://prove2.me/submissions/3e23b4e4-dca5-4139-9497-669ccde66ac4

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_da.hex_b9.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_corner_rel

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
theorem _root_.solution (ham : m.val = a.val + 1) (hma : a'.val = m.val + 1) (harev : a.rev = a') (ha'rev : a'.rev = a)
    (hmrev : m.rev = m) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {X : GL (Fin n) L} (hX : X ∈ GU σ n)
    (hB : InBlock a a' X) (hBi : InBlock a a' X⁻¹) {e : WithZero (Multiplicative ℤ)}
    (hc : Valued.v ((X : Matrix (Fin n) (Fin n) L) a a') ≤ e) :
    Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) * Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) ≤ e := by
  have e1 : Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) * Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) =
      Valued.v ((X : Matrix (Fin n) (Fin n) L) a m * σ ((X : Matrix (Fin n) (Fin n) L) a m)) := by
    rw [map_mul, hσv]
  rw [e1, corner_rel ham hma harev ha'rev hmrev hX hB hBi, Valuation.map_neg]
  exact Valuation.map_add_le _ hc (by rw [hσv]; exact hc)
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
