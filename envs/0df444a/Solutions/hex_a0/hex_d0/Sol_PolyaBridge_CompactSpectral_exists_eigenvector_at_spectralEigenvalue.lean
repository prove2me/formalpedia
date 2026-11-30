-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.exists_eigenvector_at_spectralEigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:15.10313+00:00
-- url     : https://prove2.me/submissions/95992662-15d4-4880-8447-12ff5d3203e8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last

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
theorem _root_.solution {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j : ℕ} (hj : 0 < j) :
    ∃ x : H, ‖x‖ = 1 ∧ T x = spectralEigenvalue T j • x := by
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hSymmetric hPositive hInfinite j
  refine ⟨f.vectors (j - 1), ?_, ?_⟩
  · exact f.orthonormal.norm_eq_one ⟨j - 1, by omega⟩
  · rw [f.spectralEigenvalue_eq_last hj]
    exact f.eigenvector (j - 1) (by omega)
end PolyaBridge.CompactSpectral
