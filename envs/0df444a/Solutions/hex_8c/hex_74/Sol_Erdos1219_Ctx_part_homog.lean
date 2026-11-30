-- Prove2me | solution 1 for Erdos1219.Ctx.part_homog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:48:59.934857+00:00
-- url     : https://prove2.me/submissions/ef70ca92-2276-490b-968d-00eb7f2a8c33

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
theorem _root_.solution (δ : Bool) (k : ℕ) : Homog S.f δ (S.part δ k) := by
  cases δ
  · exact (S.blocks_good k).hom1
  · exact (S.blocks_good k).hom2
end Erdos1219.Ctx
