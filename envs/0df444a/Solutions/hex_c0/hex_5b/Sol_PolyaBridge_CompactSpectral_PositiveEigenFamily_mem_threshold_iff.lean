-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.mem_threshold_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:10.77728+00:00
-- url     : https://prove2.me/submissions/98775312-294d-4083-b91f-873c0ad804a8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_05.hex_40.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_value_le
public import Theorems.hex_a4.hex_c0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_threshold_le_last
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
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T j) (hj : 0 < j) {s : ℝ} :
    s ∈ SpectralThreshold T j ↔ 0 < s ∧ s ≤ spectralEigenvalue T j := by
  rw [f.spectralEigenvalue_eq_last hj]
  constructor
  · intro hs
    exact ⟨hs.1, f.threshold_le_last hj hs⟩
  · rintro ⟨hs0, hsLast⟩
    refine ⟨hs0, (fun i : Fin j => f.vectors i), f.orthonormal,
      (fun i : Fin j => f.values i), ?_⟩
    intro i
    exact ⟨f.eigenvector i i.isLt,
      hsLast.trans (f.value_le i.isLt (by omega) (by omega))⟩
end PolyaBridge.CompactSpectral.PositiveEigenFamily
