-- Prove2me | solution 1 for Erdos274.enatCard_eq_iff_natCard_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:29.657854+00:00
-- url     : https://prove2.me/submissions/72f7f75d-19af-41a2-86d9-9c24ae6acf29

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {α β : Type u}
namespace Erdos274
theorem _root_.solution [Finite α] [Finite β] :
    ENat.card α = ENat.card β ↔ Nat.card α = Nat.card β := by
  rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ENat.natCast_inj]
end Erdos274
