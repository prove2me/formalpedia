-- Prove2me | solution 1 for Erdos274.erdos_274.variants.solvable_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:15.229877+00:00
-- url     : https://prove2.me/submissions/dc8f53b8-a9ea-4ab0-bc58-b6548dd12ab7

module
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Theorems.hex_77.hex_66.Thm_Erdos274_herzog_schonheim_variants_solvable
public import Theorems.hex_c6.hex_11.Thm_Erdos274_erdos_274_variants_solvable

set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274
namespace Erdos274
namespace erdos_274.variants
theorem _root_.solution {G : Type*} [Fintype G] [Group G]
    [Group.IsSolvable G] (hG : 1 < Fintype.card G) {ι : Type*} [Fintype ι]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) :=
  erdos_274.variants.solvable
    ((ENat.one_lt_card_iff_nontrivial G).mpr (Fintype.one_lt_card_iff_nontrivial.mp hG)) P hι
end erdos_274.variants
end Erdos274
