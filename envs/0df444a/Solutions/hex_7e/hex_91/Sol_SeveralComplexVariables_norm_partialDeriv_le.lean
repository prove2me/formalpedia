-- Prove2me | solution 1 for SeveralComplexVariables.norm_partialDeriv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:14.905156+00:00
-- url     : https://prove2.me/submissions/024728ce-bab1-40cd-93a8-26ed7979b44c

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Theorems.hex_ec.hex_b1.Thm_SeveralComplexVariables_update_mem_closedBall
public import Theorems.hex_df.hex_78.Thm_SeveralComplexVariables_norm_partialDeriv_le_of_slice

set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) {z : ι → ℂ} (i : ι) {r M : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ U) (hM : ∀ w ∈ closedBall z r, ‖f w‖ ≤ M) :
    ‖partialDeriv i f z‖ ≤ M / r := by
  apply norm_partialDeriv_le_of_slice i hr
  · intro w hw
    exact ((hf _ (hball (update_mem_closedBall hr.le hw))).differentiableAt.comp w
      (hasDerivAt_update z i w).differentiableAt).differentiableWithinAt
  · intro w hw
    exact hM _ (update_mem_closedBall hr.le (sphere_subset_closedBall hw))
end SeveralComplexVariables
