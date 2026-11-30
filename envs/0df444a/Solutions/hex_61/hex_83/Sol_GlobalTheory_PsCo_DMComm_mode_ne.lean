-- Prove2me | solution 1 for GlobalTheory.PsCo.DMComm.mode_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:11.613111+00:00
-- url     : https://prove2.me/submissions/643385f6-c30b-4470-a037-0325cfec3473

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.DMComm
variable {n : ℕ}
namespace GlobalTheory.PsCo.DMComm
theorem _root_.solution (ε : Fin n → Bool) (w x : Mode ε) : x.1.2 ≠ w.1.1 := by
  intro h
  have h1 := x.2.2
  rw [h, w.2.1] at h1
  exact absurd h1 (by simp)
end GlobalTheory.PsCo.DMComm
