-- Prove2me | solution 3 for GlobalTheory.Kg.trOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:45.502213+00:00
-- url     : https://prove2.me/submissions/c3c019bf-b314-4887-b183-77a15d604c1f

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ}
theorem solution {ε : T → Fin n → Bool} (E : T → Fin n → Fin n → Module.End ℂ M) (x : NC ε) :
    trOp E x = E x.1.1 x.1.2.2 x.1.2.1 := by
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
  | (try unfold trOp; first | rfl | simp_all | ring | omega | grind | aesop)
