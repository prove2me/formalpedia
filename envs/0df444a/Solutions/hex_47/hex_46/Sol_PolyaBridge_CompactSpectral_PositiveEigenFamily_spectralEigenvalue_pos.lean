-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:55.081133+00:00
-- url     : https://prove2.me/submissions/d5724b38-1b2a-4b36-92f2-109f3b5dc814

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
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
theorem _root_.solution (f : PositiveEigenFamily T j) (hj : 0 < j) :
    0 < spectralEigenvalue T j := by
  rw [f.spectralEigenvalue_eq_last hj]
  exact f.positive (j - 1) (by omega)
end PolyaBridge.CompactSpectral.PositiveEigenFamily
