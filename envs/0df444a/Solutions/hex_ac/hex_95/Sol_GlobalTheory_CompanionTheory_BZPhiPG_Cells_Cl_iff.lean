-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Cells.Cl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:28:11.906164+00:00
-- url     : https://prove2.me/submissions/ceb065fd-ec6d-41ea-ab36-6393059de08e

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Cells
theorem _root_.solution (i t : ℕ) (p : Mir k ((i + 1) + t + 1)) : p ∈ Cl k i t ↔ ∀ c : Fin ((i + 1) + t + 1), c.val < i + 1 →
    (mirabolicProjection k _ p⁻¹ : GL (Fin ((i + 1) + t + 1)) k).val (Fin.last ((i + 1) + t)) c = 0 := by
  constructor
  · intro h c hc
    exact h ⟨c.val, hc⟩
  · intro h c
    exact h (Fin.castLE (by omega) c) c.2
end GlobalTheory.CompanionTheory.BZPhiPG.Cells
