-- Prove2me | solution 1 for norm_le_one_of_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:24.184411+00:00
-- url     : https://prove2.me/submissions/0437941e-373a-4e8b-9199-a4ca8dacc5c4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution {W : E →L[ℂ] E} (hW : W ∈ unitary (E →L[ℂ] E)) : ‖W‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hW x, one_mul]
