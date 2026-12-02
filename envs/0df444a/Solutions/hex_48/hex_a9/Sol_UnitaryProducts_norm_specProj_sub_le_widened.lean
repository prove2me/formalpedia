-- Prove2me | solution 1 for UnitaryProducts.norm_specProj_sub_le_widened
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:13.75986+00:00
-- url     : https://prove2.me/submissions/98257d2e-b45b-4d45-9517-e3b0eb22eb54

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_fb.hex_d1.Thm_UnitaryProducts_norm_specProj_sub_le_widened_residual
public import Theorems.hex_1d.hex_a5.Thm_UnitaryProducts_norm_leak_le_norm


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hgap : HasGap hA m c δ) :
    ‖specProj hA (Metric.closedBall m c) - specProj hA' (Metric.closedBall m (c + δ / 2))‖
      ≤ 2 * ‖A - A'‖ / δ :=
  (norm_specProj_sub_le_widened_residual hA hA' hc hδ hgap).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (_root_.max_le (norm_leak_le_norm (isStarProjection_specProj hA _)
          (isStarProjection_specProj hA' _) _)
        (norm_leak_le_norm (isStarProjection_specProj hA' _)
          (isStarProjection_specProj hA _) _))
      (by norm_num)) hδ.le)
end UnitaryProducts
