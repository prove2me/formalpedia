-- Prove2me | solution 1 for LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:04.976806+00:00
-- url     : https://prove2.me/submissions/23147702-62f5-4e05-ab9c-d893b029b1d6

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  calc
    RCLike.re (inner 𝕜 (T x) x) =
        RCLike.re (∑ i : Fin n, inner 𝕜 (T x) (b i) * inner 𝕜 (b i) x) := by
      rw [OrthonormalBasis.sum_inner_mul_inner b]
    _ = ∑ i : Fin n, hT.eigenvalues hn i * ‖b.repr x i‖ ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT x (b i), hT.apply_eigenvectorBasis hn i, inner_smul_right]
      rw [mul_assoc, RCLike.re_ofReal_mul]
      rw [inner_mul_symm_re_eq_norm]
      rw [norm_mul, OrthonormalBasis.repr_apply_apply]
      rw [← inner_conj_symm x (b i), RCLike.norm_conj]
      ring
end LinearMap.IsSymmetric
