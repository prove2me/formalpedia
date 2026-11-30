-- Prove2me | solution 1 for RamanujanNested.truncRadicalNS_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:42.127177+00:00
-- url     : https://prove2.me/submissions/f8046470-5810-4bb0-9011-e45ac0e37a3a

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_31.hex_5b.Thm_RamanujanNested_truncRadicalNS_bounded
public import Theorems.hex_65.hex_77.Thm_RamanujanNested_truncRadicalNS_monotone

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadicalNS n N) atTop (𝓝 L) ∧ 1 ≤ L ∧ L ≤ N := by
  have hmono := truncRadicalNS_monotone hn hN
  have hbdd : BddAbove (Set.range (truncRadicalNS n N)) := by
    refine ⟨N, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (truncRadicalNS_bounded hn hN d).2
  refine ⟨⨆ i, truncRadicalNS n N i, tendsto_atTop_ciSup hmono hbdd, ?_, ?_⟩
  · exact le_ciSup_of_le hbdd 0 (truncRadicalNS_bounded hn hN 0).1
  · apply ciSup_le
    intro d
    exact (truncRadicalNS_bounded hn hN d).2
end RamanujanNested
