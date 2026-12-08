-- Prove2me | solution 3 for PI.UnitaryApproxFinWork.scU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:45.617817+00:00
-- url     : https://prove2.me/submissions/01c36920-d1a1-4cb0-9abe-c462632c8836

import Mathlib
import Definitions.hex_42.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_WeakApproxF
import Definitions.hex_60.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_MemIntOEOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open PI PI.UnitaryApproxFinWork
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution {A : Type} [CommRing A] (a b : A) (h : a * b = 1) :
    ((scU (n := n) a b h : GL n A) : Matrix n n A) = a • 1 := by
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
