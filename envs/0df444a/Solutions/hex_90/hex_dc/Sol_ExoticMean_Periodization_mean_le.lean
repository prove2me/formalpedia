-- Prove2me | solution 1 for ExoticMean.Periodization.mean_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:11.668234+00:00
-- url     : https://prove2.me/submissions/0b9c0b1d-ca07-43f8-88cb-97043e20bae4

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_53.hex_23.Thm_ExoticMean_Periodization_periodize_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (f g : TestFunction) (hle : ∀ᵐ r ∂volume, f.val r ≤ g.val r) :
    m (periodize f) ≤ m (periodize g) := by
  have hp : ∀ᵐ r ∂volume, 0 ≤ (periodize g - periodize f).val r := by
    filter_upwards [periodize_le f g hle,
      Lp.coeFn_sub (periodize g).val (periodize f).val] with r hr hs
    exact hs.symm ▸ sub_nonneg.mpr hr
  have hm := hpos (periodize g - periodize f) hp
  change 0 ≤ m (periodize g - periodize f) at hm
  rw [map_sub] at hm
  linarith
end ExoticMean.Periodization
