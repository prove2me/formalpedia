-- Prove2me | solution 1 for Csg.idsQ2_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:54:56.73693+00:00
-- url     : https://prove2.me/submissions/3c11aeae-9acd-4ce9-a101-427a37a271d9

import Definitions.hex_b1.hex_aa.Def_Csg_BackwardInduction
import Definitions.hex_d5.hex_d6.Def_Csg_CsgMonotone
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_55.hex_95.Def_Csg_IntrusionDetection
import Theorems.hex_68.hex_09.Thm_Csg_attackAction_sum
import Theorems.hex_6d.hex_08.Thm_Csg_CSG_bwInd_zero
attribute [local simp] Csg.CSG.bwInd_zero



set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution : idsQ2 ∈ stdSimplex ℝ AttackAction :=
  ⟨fun a => by cases a <;> norm_num [idsQ2], by simp only [attackAction_sum, idsQ2]; norm_num⟩
end Csg
