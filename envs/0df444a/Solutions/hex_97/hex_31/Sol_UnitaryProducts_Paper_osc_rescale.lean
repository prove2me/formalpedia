-- Prove2me | solution 1 for UnitaryProducts.Paper.osc_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:22:56.294158+00:00
-- url     : https://prove2.me/submissions/3a863a3c-98ff-41d1-9fee-38d0104d7d5b

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) {T : ℝ} (hT : 0 < T) (n : ℕ) (s : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∫ x in T * s j..T * s (j + 1),
        ‖H (x / T) - H ((T * s j + T * s (j + 1)) / 2 / T)‖ =
      T * ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - H ((s j + s (j + 1)) / 2)‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm : (T * s j + T * s (j + 1)) / 2 / T = (s j + s (j + 1)) / 2 := by field_simp
  have hc := intervalIntegral.integral_comp_div
    (fun y ↦ ‖H y - H ((s j + s (j + 1)) / 2)‖) hT.ne' (a := T * s j) (b := T * s (j + 1))
  rw [hm, hc, mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hT.ne', smul_eq_mul]
end UnitaryProducts.Paper
