-- Prove2me | solution 1 for UnitaryProducts.norm_shift_proj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:13:40.944181+00:00
-- url     : https://prove2.me/submissions/51043d35-6ae5-4a74-9929-2a7fc2d54962

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_ca.hex_cb.Thm_UnitaryProducts_norm_sq_proj
public import Theorems.hex_55.hex_5a.Thm_UnitaryProducts_norm_sq_shift_proj

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical
namespace UnitaryProducts
theorem _root_.solution {m c : ℝ} (hc : 0 ≤ c) (hT : IsDiag b ev T) {S : Set ℝ}
    (hS : ∀ i, ev i ∈ S → |ev i - m| ≤ c) (x : (EuclideanSpace ℂ (Fin d))) :
    ‖(T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)‖ ≤ c *
      ‖proj b ev S x‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_sq_shift_proj b ev hT, norm_sq_proj, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs (ev i - m)]; exact pow_le_pow_left₀ (abs_nonneg _) (hS i hi) 2) (sq_nonneg _)
end UnitaryProducts
