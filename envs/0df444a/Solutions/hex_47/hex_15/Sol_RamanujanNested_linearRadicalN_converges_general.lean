-- Prove2me | solution 1 for RamanujanNested.linearRadicalN_converges_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:36:47.919327+00:00
-- url     : https://prove2.me/submissions/f48b9b1a-c962-4b31-b3ce-fdfb46d59a18

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
public import Theorems.hex_fa.hex_37.Thm_RamanujanNested_linearCoeffN_bounded_general
public import Theorems.hex_91.hex_c8.Thm_RamanujanNested_truncRadicalN_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n (linearCoeff m N) 1 d) atTop (𝓝 L) ∧ L ≤ N + 1 := by
  have hnonneg : ∀ k, 0 ≤ linearCoeff m N k := fun k => by
    unfold linearCoeff
    have hk2 : (-2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    nlinarith [hk2]
  have hmono : Monotone (fun d => rollUpN n (linearCoeff m N) 1 d) :=
    truncRadicalN_monotone n (linearCoeff m N) hnonneg
  have hbdd : BddAbove (Set.range (fun d => rollUpN n (linearCoeff m N) 1 d)) := by
    refine ⟨N + 1, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (linearCoeffN_bounded_general hn hm hN d).2
  refine ⟨⨆ i, rollUpN n (linearCoeff m N) 1 i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (linearCoeffN_bounded_general hn hm hN d).2
end RamanujanNested
