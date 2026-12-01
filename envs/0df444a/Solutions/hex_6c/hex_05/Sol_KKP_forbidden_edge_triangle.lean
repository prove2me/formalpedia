-- Prove2me | solution 1 for KKP.forbidden_edge_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:57.233056+00:00
-- url     : https://prove2.me/submissions/98daa6cd-00fd-4370-8aa7-9568ef8ea32f

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution {i j : Fin 5} (h : forbiddenGraph.Adj i j) :
    ∃ k : Fin 5, forbiddenGraph.Adj i k ∧ forbiddenGraph.Adj j k := by
  revert i j
  decide +kernel
end KKP
