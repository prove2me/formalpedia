-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_integral_sub_of_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:56.566175+00:00
-- url     : https://prove2.me/submissions/d5545537-775d-412c-b404-210fd10e21a6

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_42.hex_15.Def_UnitaryProducts_Evolution_RegulatedDuhamel
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_3f.hex_1a.Thm_UnitaryProducts_norm_sub_le_integral_sub_off_countable


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H G U V : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt V (-I • (G t * V t)) (Icc a b) t)
    (hUU : ∀ t ∈ Icc a b, star (U t) * U t = 1)
    (hVV : ∀ t ∈ Icc a b, star (V t) * V t = 1)
    (hUV : U a = V a)
    (hHreg : Regulated H a b) (hGreg : Regulated G a b) :
    ‖U b - V b‖ ≤ ∫ t in a..b, ‖H t - G t‖ := by
  exact norm_sub_le_integral_sub_off_countable S hS hab hUc hVc hU hV hUU hVV hUV
    (((hHreg.intervalIntegrable_on hab).sub (hGreg.intervalIntegrable_on hab)).norm)
end UnitaryProducts
