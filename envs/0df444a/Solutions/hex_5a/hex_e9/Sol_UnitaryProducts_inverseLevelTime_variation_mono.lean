-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_variation_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:54.518288+00:00
-- url     : https://prove2.me/submissions/34def4dd-1305-47c5-8204-a07b9e5b9772

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_0e.hex_87.Thm_UnitaryProducts_inverseLevelTime_mono
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero


attribute [local simp] UnitaryProducts.variationGauge_self

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H : ℝ → 𝕄) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} :
    Monotone (inverseLevelTime (variationGauge H 0) T n) := by
  refine inverseLevelTime_mono hT ?_
  rw [variationGauge_self, sub_zero]
  exact ENNReal.toReal_nonneg
end UnitaryProducts
