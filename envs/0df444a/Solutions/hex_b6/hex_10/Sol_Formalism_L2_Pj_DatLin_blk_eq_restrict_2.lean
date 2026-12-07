-- Prove2me | solution 2 for Formalism.L2.Pj.DatLin.blk_eq_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:42.278639+00:00
-- url     : https://prove2.me/submissions/b5722b26-ae76-48ab-a55a-8ac290eeead4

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
