-- Prove2me | solution 1 for UnitaryProducts.variationGauge_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:53.593194+00:00
-- url     : https://prove2.me/submissions/2f6c311b-22e1-4e5b-945d-1cfb73ab20ec

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero



set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H : ℝ → 𝕄) (a : ℝ) : variationGauge H a a = 0 := by
  simp only [variationGauge, eVariationOn.subsingleton H ((Icc_self a).symm ▸
    subsingleton_singleton), ENNReal.toReal_zero]
end UnitaryProducts
