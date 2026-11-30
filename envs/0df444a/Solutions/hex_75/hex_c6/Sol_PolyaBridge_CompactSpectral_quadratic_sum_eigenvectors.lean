-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.quadratic_sum_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:06.517664+00:00
-- url     : https://prove2.me/submissions/f6f9eefe-04a8-429c-9739-83ac286d4993

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
    (hEigen : ∀ i, T (g i) = ν i • g i) (c : Fin n → ℝ) :
    ⟪T (∑ i, c i • g i), ∑ i, c i • g i⟫_ℝ = ∑ i, ν i * c i ^ 2 := by
  classical
  rw [map_sum, sum_inner]
  simp_rw [map_smul, hEigen, smul_smul, real_inner_smul_left,
    hg.inner_right_fintype c]
  apply Finset.sum_congr rfl
  intro i _
  ring
end PolyaBridge.CompactSpectral
