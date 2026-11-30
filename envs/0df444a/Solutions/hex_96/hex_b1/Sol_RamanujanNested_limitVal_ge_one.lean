-- Prove2me | solution 1 for RamanujanNested.limitVal_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:00:37.663409+00:00
-- url     : https://prove2.me/submissions/f3406fc8-688a-48c6-94a5-106843c0e611

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_ba.hex_c6.Thm_RamanujanNested_classicalCoeff_bounded

section
namespace RamanujanNested
open Filter Topology
section Basic
private theorem limitVal_bddAbove {N : ℝ} (hN : 2 ≤ N) :
    BddAbove (Set.range (truncRadical (classicalCoeff N))) := by
  refine ⟨N, ?_⟩
  rintro x ⟨d, rfl⟩
  exact (classicalCoeff_bounded (by linarith) d).2
end Basic
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) : 1 ≤ limitVal N := by
  have h0 : truncRadical (classicalCoeff N) 0 = 1 := rfl
  rw [← h0]
  exact le_ciSup (limitVal_bddAbove hN) 0
end RamanujanNested
