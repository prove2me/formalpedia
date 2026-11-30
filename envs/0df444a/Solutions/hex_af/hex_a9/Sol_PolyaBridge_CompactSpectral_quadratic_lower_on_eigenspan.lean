-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.quadratic_lower_on_eigenspan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:55.762583+00:00
-- url     : https://prove2.me/submissions/47865dab-9c49-4b52-a131-5b211585fb88

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_60.hex_87.Thm_PolyaBridge_CompactSpectral_norm_sq_sum_orthonormal
public import Theorems.hex_75.hex_c6.Thm_PolyaBridge_CompactSpectral_quadratic_sum_eigenvectors

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution {T : H →L[ℝ] H} {n : ℕ}
    {g : Fin n → H} (hg : Orthonormal ℝ g) (ν : Fin n → ℝ)
    (hEigen : ∀ i, T (g i) = ν i • g i) {s : ℝ} (hs : ∀ i, s ≤ ν i)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range g)) :
    s * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [← hc, norm_sq_sum_orthonormal hg c,
    quadratic_sum_eigenvectors hg ν hEigen c, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
end PolyaBridge.CompactSpectral
