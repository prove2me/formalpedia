-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.exists_orthonormal_positive_eigenfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:26.723143+00:00
-- url     : https://prove2.me/submissions/834ed301-46d0-433f-a0f1-309c7c42e4d7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_09.hex_42.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_antitoneOn_values
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily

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
    (hInfinite : ¬ Module.Finite ℝ H) (n : ℕ) :
    ∃ f : PositiveEigenFamily T n,
      Orthonormal ℝ (fun i : Fin n => f.vectors i) ∧ AntitoneOn f.values (Iio n) := by
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hSymmetric hPositive hInfinite n
  exact ⟨f, f.orthonormal, f.antitoneOn_values⟩
end PolyaBridge.CompactSpectral
