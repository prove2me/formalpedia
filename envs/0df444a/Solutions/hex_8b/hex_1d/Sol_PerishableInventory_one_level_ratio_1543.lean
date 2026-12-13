-- Prove2me | solution 1 for PerishableInventory.one_level_ratio_1543
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:40.254297+00:00
-- url     : https://prove2.me/submissions/03f7f20c-dfb3-4749-9b3f-d3f4a05524ab

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_ab.hex_68.Thm_PerishableInventory_one_level_guarantee_root
import Theorems.hex_59.hex_00.Thm_PerishableInventory_fixed_root_facts
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-- Sketch: C1 - B ≤ γ (C* - B) with γ = 1/(1 - x) < 1.542212 at the root x of ψ = 1, and
B ≤ C*, give C1 ≤ γ C* ≤ 1.543 C*. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (1543 / 1000) * optCost μ m h p w := by
  obtain ⟨x, ⟨⟨hx0, hx1⟩, hψ⟩, -⟩ := fixed_root_facts.1 1 one_pos le_rfl
  have hdig : 1 / (1 - x) < 1542212 / 1000000 := (fixed_root_facts.2 x hx0 hx1 hψ).2.1.2
  have hT := (one_level_guarantee_root μ hμ hint m hm h p w hh hp hw x hx0 hx1 hψ).2
  have hB := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have h1x : 0 < 1 - x := by linarith
  have hγ1 : 1 ≤ ENNReal.ofReal (1 / (1 - x)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ h1x]
    linarith
  calc menuCost μ m h p w 1
      ≤ (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) + ENNReal.ofReal (nvCost μ h p) :=
        le_tsub_add
    _ ≤ ENNReal.ofReal (1 / (1 - x)) * (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p))
          + ENNReal.ofReal (1 / (1 - x)) * ENNReal.ofReal (nvCost μ h p) :=
        add_le_add hT (le_mul_of_one_le_left' hγ1)
    _ = ENNReal.ofReal (1 / (1 - x)) * optCost μ m h p w := by
        rw [← mul_add, tsub_add_cancel_of_le hB]
    _ ≤ ENNReal.ofReal (1543 / 1000) * optCost μ m h p w := by
        gcongr ENNReal.ofReal ?_ * _
        linarith
