-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:47.161143+00:00
-- url     : https://prove2.me/submissions/a60e0656-d84a-4310-98d7-01ca875af3eb

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_54.hex_ce.Thm_ExoticMean_Periodization_TestFunction_summable_shifts
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (f g : TestFunction)
    (hle : ∀ᵐ r ∂volume, f.val r ≤ g.val r) :
    ∀ᵐ r ∂volume, (periodize f).val r ≤ (periodize g).val r := by
  filter_upwards [f.periodize_ae, g.periodize_ae, ae_shifts hle] with r hf hg hr
  rw [hf, hg]
  exact (f.summable_shifts r).tsum_le_tsum hr (g.summable_shifts r)
end ExoticMean.Periodization
