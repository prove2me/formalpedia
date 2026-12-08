-- Prove2me | solution 3 for BrooksTheorem.Aux.restr_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:41.537409+00:00
-- url     : https://prove2.me/submissions/af66e928-8524-4f0b-93f6-65f8daecd442

module
public import Definitions.hex_21.hex_45.Def_BrooksLib_Greedy
public import Definitions.hex_16.hex_a6.Def_BrooksLib_BrooksCore
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open BrooksTheorem
open BrooksTheorem.Aux
variable {V : Type*}
theorem solution {H : SimpleGraph V} {S : Set V} {u v : V} :
    (restr H S).Adj u v ↔ H.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold restr; try unfold Adj; try unfold H.Adj; first | tauto | simp_all | grind | aesop)
