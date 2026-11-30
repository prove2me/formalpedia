-- Prove2me | solution 2 for FactorialHypergraph.gMaj_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:03:59.758125+00:00
-- url     : https://prove2.me/submissions/40c9f035-45d5-420c-834b-c95ce5c17503

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

set_option maxHeartbeats 400000 in
theorem solution : gMaj 1 = 1 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [gMaj]; done)
  | (simp [gMaj] <;> ring)
  | (unfold gMaj <;> simp)
  | (simp only [gMaj] <;> rfl)
