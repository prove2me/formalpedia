-- Prove2me | solution 1 for RamanujanNested.oscillatory_converges_small_alpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:40.04887+00:00
-- url     : https://prove2.me/submissions/63f5adf3-6765-4ec2-96b3-cbbba567b9cf

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Theorems.hex_93.hex_26.Thm_RamanujanNested_oscillatory_bounds
public import Theorems.hex_38.hex_dc.Thm_RamanujanNested_truncRadical_converges


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ L : ℝ, Filter.Tendsto (truncRadical (oscillatoryCoeff α)) Filter.atTop (nhds L) := by
  have hA : (0 : ℝ) ≤ 1 + α := by linarith
  have ha_nonneg : ∀ k, 0 ≤ oscillatoryCoeff α k := fun k => by
    have := (oscillatory_bounds hα0 k).1; linarith
  have ha_le : ∀ k, oscillatoryCoeff α k ≤ 1 + α := fun k => (oscillatory_bounds hα0 k).2
  exact truncRadical_converges hA (oscillatoryCoeff α) ha_nonneg ha_le
end RamanujanNested
