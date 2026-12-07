-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZPhiPG.Cells.ePG_true_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:51.568511+00:00
-- url     : https://prove2.me/submissions/77101032-27a0-448d-8819-8afbfd2cda60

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
variable {k : Type} [Field k]
theorem solution (I T : ℕ) (x : Fin T) : (ePG I T ⟨true, x⟩ : Fin (I + T + 1)).val = I + x := by 
  rfl
