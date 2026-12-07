-- Prove2me | solution 2 for GlobalTheory.TorsionForm.Gauge.frameAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:46.478517+00:00
-- url     : https://prove2.me/submissions/920b0b33-f492-4cdb-b73e-19c68cd9cdb6

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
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
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
theorem solution (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (b : E)
    (w : Ext (n + n + g)) : frameAt n τ γ b w = frameMap n (den γ (τ b)) w := by 
  rfl
