-- Prove2me | solution 1 for RamanujanNested.primeRadicalN_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:02:28.167269+00:00
-- url     : https://prove2.me/submissions/7be0bad9-de29-4311-8b57-2ad0e949cba1

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
public import Theorems.hex_dc.hex_58.Thm_RamanujanNested_primeCoeffN_bounded
public import Theorems.hex_48.hex_79.Thm_RamanujanNested_primeCoeff_nonneg
public import Theorems.hex_91.hex_c8.Thm_RamanujanNested_truncRadicalN_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n primeCoeff 1 d) atTop (𝓝 L) ∧ L ≤ 17 := by
  have hmono : Monotone (fun d => rollUpN n primeCoeff 1 d) :=
    truncRadicalN_monotone n primeCoeff primeCoeff_nonneg
  have hbdd : BddAbove (Set.range (fun d => rollUpN n primeCoeff 1 d)) := by
    refine ⟨17, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (primeCoeffN_bounded n hn d).2
  refine ⟨⨆ i, rollUpN n primeCoeff 1 i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (primeCoeffN_bounded n hn d).2
end RamanujanNested
