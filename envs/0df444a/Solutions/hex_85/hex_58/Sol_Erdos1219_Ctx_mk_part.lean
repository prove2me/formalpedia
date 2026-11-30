-- Prove2me | solution 1 for Erdos1219.Ctx.mk_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:49:13.409643+00:00
-- url     : https://prove2.me/submissions/503d68b3-99f3-4be5-b4ad-c9a0963dd2bd

import Definitions.hex_54.hex_44.Def_Erdos1219_Defs
import Definitions.hex_db.hex_50.Def_Erdos1219_CardinalLemmas
import Definitions.hex_a6.hex_2e.Def_Erdos1219_Ramsey
import Definitions.hex_66.hex_37.Def_Erdos1219_UnbalancedErdosRado
import Definitions.hex_86.hex_7e.Def_Erdos1219_Canonization

set_option autoImplicit false
open Cardinal Ordinal Function
open Erdos1219
universe u
open Erdos1219.Ctx
variable {V : Type u} (S : Ctx V)
namespace Erdos1219.Ctx
theorem _root_.solution (δ : Bool) (k : ℕ) : #(S.part δ k) = S.μ k := by
  cases δ
  · exact (S.blocks_good k).mk1
  · exact (S.blocks_good k).mk2
end Erdos1219.Ctx
