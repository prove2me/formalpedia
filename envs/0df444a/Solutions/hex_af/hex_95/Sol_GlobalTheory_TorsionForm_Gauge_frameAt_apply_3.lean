-- Prove2me | solution 3 for GlobalTheory.TorsionForm.Gauge.frameAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:34.362489+00:00
-- url     : https://prove2.me/submissions/7ebb7f69-755f-4f0a-a3c3-b13c61db1dbe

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold frameAt; try unfold frameMap; try unfold den; first | rfl | simp_all | ring | omega | grind | aesop)
