-- Prove2me | solution 3 for BrooksTheorem.Aux.sq_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:38.796508+00:00
-- url     : https://prove2.me/submissions/ac5ecd39-8bd0-4679-a881-ecda5532b926

module
public import Definitions.hex_21.hex_45.Def_BrooksLib_Greedy
public import Definitions.hex_13.hex_fd.Def_BrooksLib_Cycle
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open BrooksTheorem
open BrooksTheorem.Aux
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) (h2 : ∀ v, (nb G v).card = 2) (v0 v1 : V) (h01 : G.Adj v0 v1)
theorem solution (n : ℕ) :
    sq G v0 v1 (n + 2) = other G (sq G v0 v1 (n + 1)) (sq G v0 v1 n) := by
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
  | (try unfold other; first | rfl | omega | ring | norm_num | simp_all | grind)
