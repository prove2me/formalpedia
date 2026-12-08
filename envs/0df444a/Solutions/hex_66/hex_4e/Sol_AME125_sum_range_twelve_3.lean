-- Prove2me | solution 3 for AME125.sum_range_twelve
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:49.795777+00:00
-- url     : https://prove2.me/submissions/da86d77f-db43-4413-be32-fb561cf938b5

module
public import Definitions.hex_e9.hex_03.Def_AME125_Data
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Definitions.hex_a7.hex_2b.Def_AME125_Certificate
set_option autoImplicit false
@[expose] public section
public section
open AME125
open scoped Matrix
theorem solution {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 12).map f).sum = ∑ j : Fin 12, f j := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
