-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.last_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:32.069769+00:00
-- url     : https://prove2.me/submissions/a3a1c3d5-f0f8-4e65-a9dc-9fc904737ad1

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
theorem _root_.solution (f g : PositiveEigenFamily T j) (hj : 0 < j) :
    f.values (j - 1) = g.values (j - 1) := by
  rw [← f.spectralEigenvalue_eq_last hj, ← g.spectralEigenvalue_eq_last hj]
end PolyaBridge.CompactSpectral.PositiveEigenFamily
