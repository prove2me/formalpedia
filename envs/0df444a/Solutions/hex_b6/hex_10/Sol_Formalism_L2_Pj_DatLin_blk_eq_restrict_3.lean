-- Prove2me | solution 3 for Formalism.L2.Pj.DatLin.blk_eq_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:32.764578+00:00
-- url     : https://prove2.me/submissions/8a83d7af-893f-4300-bd80-961cb8003f89

import Mathlib
import Definitions.hex_16.hex_a1.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.DatLin
open Matrix Complex
variable {ι n : Type} [Fintype ι] [Fintype n]
theorem solution (N : ι → Matrix n n ℂ) : blk N = (blkC N).restrictScalars ℝ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold blk; try unfold blkC; try unfold restrictScalars; first | rfl | ring | abel | norm_num | simp_all | grind)
