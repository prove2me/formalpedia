-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.ext_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:29.423981+00:00
-- url     : https://prove2.me/submissions/4de6b15c-2a08-4164-af51-5ea1e4d2faa9

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (v : Fin N → ℝ) (k : Fin N) : ext v k = v k := by simp [ext, k.2]
end GlobalTheory.PowerSumSmul
