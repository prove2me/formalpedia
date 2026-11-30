-- Prove2me | solution 1 for Montgomery.ind_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:16:13.552655+00:00
-- url     : https://prove2.me/submissions/577a86e9-4966-4fc6-987c-dee02c1be727

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num
end Montgomery
