-- Prove2me | solution 1 for Cage87.isRegular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T20:28:11.875194+00:00
-- url     : https://prove2.me/submissions/1d179c21-d053-4583-a104-9fc76413f3a3

module
public import Definitions.hex_11.hex_1c.Def_Cage87_Check
public import Definitions.hex_7f.hex_78.Def_Cage87_Data
public import Definitions.hex_31.hex_77.Def_Cage87_Chunks
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_fd.hex_14.Def_Cage87_Bridge
public import Theorems.hex_a9.hex_c2.Thm_Cage87_degree_eq

set_option autoImplicit true
@[expose] public section
public section
open Cage87
open SimpleGraph
namespace Cage87
theorem _root_.solution : G.IsRegularOfDegree 8 := degree_eq
end Cage87
