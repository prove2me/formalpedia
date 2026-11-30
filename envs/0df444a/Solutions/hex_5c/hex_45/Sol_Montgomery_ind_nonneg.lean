-- Prove2me | solution 1 for Montgomery.ind_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:37:21.730001+00:00
-- url     : https://prove2.me/submissions/2703c41f-9335-40b9-b961-e22f76c642db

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
theorem _root_.solution (P : Prop) [Decidable P] : 0 ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num
end Montgomery
