-- Prove2me | solution 1 for RamanujanNested.linearRadicalN_converges_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:38:58.264113+00:00
-- url     : https://prove2.me/submissions/5de8cdc6-3d14-464e-8fb9-4aa1099aa946

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
public import Theorems.hex_e8.hex_c4.Thm_RamanujanNested_linearCoeffN_bounded_tight
public import Theorems.hex_91.hex_c8.Thm_RamanujanNested_truncRadicalN_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hm1 : m ≤ 1) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n (linearCoeff m N) 1 d) atTop (𝓝 L) ∧
      L ≤ N + tightShift m := by
  have hnonneg : ∀ k, 0 ≤ linearCoeff m N k := fun k => by
    unfold linearCoeff
    have hk2 : (-2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    nlinarith [hk2]
  have hmono : Monotone (fun d => rollUpN n (linearCoeff m N) 1 d) :=
    truncRadicalN_monotone n (linearCoeff m N) hnonneg
  have hbdd : BddAbove (Set.range (fun d => rollUpN n (linearCoeff m N) 1 d)) := by
    refine ⟨N + tightShift m, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (linearCoeffN_bounded_tight hn hm hm1 hN d).2
  refine ⟨⨆ i, rollUpN n (linearCoeff m N) 1 i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (linearCoeffN_bounded_tight hn hm hm1 hN d).2
end RamanujanNested
