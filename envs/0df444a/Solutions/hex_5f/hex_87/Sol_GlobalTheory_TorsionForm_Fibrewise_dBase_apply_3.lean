-- Prove2me | solution 3 for GlobalTheory.TorsionForm.Fibrewise.dBase_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:29.975637+00:00
-- url     : https://prove2.me/submissions/8a46614e-0a58-45e2-b172-c6bc0d9bb14a

import Mathlib
import Definitions.hex_b4.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormPoint_049da9a0b6d9fde7
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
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
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
theorem solution (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)) :
    dBase β ψ b w = ∑ j, (d10 ψ b (β j) • wedge (dt g j) w + d01 ψ b (β j) • wedge (dtb g j) w) := by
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
  | (try unfold dBase; try unfold wedge; try unfold dtb; first | rfl | simp_all | ring | omega | grind | aesop)
