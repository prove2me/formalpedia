-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_cellPrimitive_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:56.225316+00:00
-- url     : https://prove2.me/submissions/5cc83d7b-d2aa-4b0f-bc65-be1677ef4091

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_b6.hex_17.Thm_UnitaryProducts_Paper_UnitStepsProse_abs_integral_distance_of_outside
public import Theorems.hex_c1.hex_e9.Thm_UnitaryProducts_Dressed_hasDerivAt_cellPrimitive
public import Theorems.hex_82.hex_c0.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_deriv_le
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D : 𝕄) (hh : h.IsHermitian) (a b : ℝ)
    (hab : 1 / 2 ≤ min a b ∨ max a b ≤ 1 / 2) :
    ‖cellPrimitive h D b - cellPrimitive h D a‖ ≤
      (|a - 1 / 2| + |b - 1 / 2|) * |b - a| / 2 * ‖D‖ := by
  have hc : Continuous (fun t : ℝ ↦ (t - 1 / 2) • (evol h (-t) * D * evol h t)) :=
    (continuous_id.sub continuous_const).smul
      ((((continuous_evol h).comp continuous_neg).mul continuous_const).mul (continuous_evol h))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cellPrimitive h D t) (hc.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le
    (ae_of_all _ fun t ↦ by
      simpa only [← (hasDerivAt_cellPrimitive h D t).deriv] using
        norm_cellPrimitive_deriv_le h D hh t)
    ((by fun_prop : Continuous fun t : ℝ ↦ |t - 1 / 2| * ‖D‖).intervalIntegrable _ _)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, abs_mul, abs_of_nonneg (norm_nonneg D),
    Paper.UnitStepsProse.abs_integral_distance_of_outside hab]
end UnitaryProducts.Dressed
