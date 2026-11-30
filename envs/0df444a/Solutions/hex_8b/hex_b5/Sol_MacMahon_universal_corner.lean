-- Prove2me | solution 1 for MacMahon.universal_corner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:14:16.850732+00:00
-- url     : https://prove2.me/submissions/64cb51db-29f8-4ff0-aa1d-cbbeb1eba7cf

module
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Theorems.hex_b3.hex_ec.Thm_MacMahon_every_corner


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory) (h : Universal a) (c : Corner) :
    ∃ p : Pair, HasCorner p c ∧ 0 < a p := by
  obtain ⟨i,j,hij,k,hk⟩ := every_corner c
  obtain ⟨f,hf⟩ := h i j hij
  refine ⟨(f k).1, ?_, Nat.zero_lt_of_lt (f k).2.isLt⟩
  simpa [hk] using hf k
end MacMahon
