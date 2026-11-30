-- Prove2me | solution 1 for Erdos274.herzog_schonheim.variants.solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:20:29.178875+00:00
-- url     : https://prove2.me/submissions/acf3ad7d-c7ea-42dc-bf69-f531d19f0582

module
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Theorems.hex_64.hex_0d.Thm_Erdos274_Group_ExactCovering_exists_equal_index_of_finiteQuotientCover
public import Theorems.hex_b9.hex_9a.Thm_Erdos274_Group_ExactCovering_finite_commonCore_quotient
public import Theorems.hex_cb.hex_a8.Thm_Erdos274_Step4_herzog_schonheim_of_solvable


set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274
set_option linter.unusedVariables false
namespace Erdos274
namespace herzog_schonheim.variants
theorem _root_.solution {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  have : Finite (G ⧸ P.commonCore) := P.finite_commonCore_quotient
  exact P.exists_equal_index_of_finiteQuotientCover
    (Step4.herzog_schonheim_of_solvable (G ⧸ P.commonCore) ι P.finiteQuotientCover hι)
end herzog_schonheim.variants
end Erdos274
