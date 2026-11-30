-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.CntHalf.lowH_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:57.113844+00:00
-- url     : https://prove2.me/submissions/a12e9dcd-7f44-4b2f-8415-f812735cbdbe

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CntHalf
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.CntHalf
theorem _root_.solution (g h : GL (Ix n) k) : lowH (g * h) = lowH g * h.1 := by
  ext i j
  simp [lowH, Matrix.mul_apply]
end GlobalTheory.CompanionTheory.Jp.CntHalf
