-- Prove2me | solution 1 for Montgomery.mem_nbrIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:37:28.40816+00:00
-- url     : https://prove2.me/submissions/506c0729-4229-48a4-8689-7ee54a8efbcb

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {v u : V} {i : Fin r} : u ∈ nbrIn G part v i ↔ G.Adj v u ∧ part u = i := by
  simp [nbrIn]
end Montgomery
