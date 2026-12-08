-- Prove2me | solution 3 for Formalism.LT.FrobP.natCast_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:59.344747+00:00
-- url     : https://prove2.me/submissions/dbd053be-0f22-4c4c-a397-d3d330a34bae

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v
open Formalism Formalism.LT Formalism.LT.FrobP
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
theorem solution (p : ℕ) : (((p : unitBall K)) : K) = (p : K) := by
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
