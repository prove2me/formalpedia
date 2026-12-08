-- Prove2me | solution 2 for GlobalTheory.CxForm.DensPow.altRows_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:59.740896+00:00
-- url     : https://prove2.me/submissions/ce2c1a74-ff8d-49b1-903f-772d6228d400

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DensPow
variable {n : ℕ}
theorem solution (v : Fin n → Fin n → ℂ) : altRows n v = ∏ a, row a (v a) := by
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
  | (try unfold altRows; try unfold row; first | rfl | simp_all | ring | omega | grind | aesop)
