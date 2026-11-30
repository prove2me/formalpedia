-- Prove2me | solution 1 for RamanujanNested.oscillatoryN_converges_small_alpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:21.892531+00:00
-- url     : https://prove2.me/submissions/948379e7-9831-4ce4-ac62-f470344256a8

module
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_58.hex_6a.Def_RamanujanNested_OscillatoryNthRoot
public import Theorems.hex_93.hex_26.Thm_RamanujanNested_oscillatory_bounds
public import Theorems.hex_16.hex_78.Thm_RamanujanNested_truncRadicalN_converges


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ L : ℝ, Filter.Tendsto (fun d => rollUpN n (oscillatoryCoeff α) 1 d)
      Filter.atTop (nhds L) := by
  have hA : (0 : ℝ) ≤ 1 + α := by linarith
  have ha_nonneg : ∀ k, 0 ≤ oscillatoryCoeff α k := fun k => by
    have := (oscillatory_bounds hα0 k).1; linarith
  have ha_le : ∀ k, oscillatoryCoeff α k ≤ 1 + α := fun k => (oscillatory_bounds hα0 k).2
  exact truncRadicalN_converges hn hA (oscillatoryCoeff α) ha_nonneg ha_le
end RamanujanNested
