-- Prove2me | solution 1 for PolyaBridge.SpectralMultiplicity.inner_eq_zero_of_distinct_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:52.640533+00:00
-- url     : https://prove2.me/submissions/4d02e8ae-063b-442d-88ec-70173968d7bf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.SpectralMultiplicity
theorem _root_.solution {T : H →L[ℝ] H}
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {μ ν : ℝ} {x y : H} (hTx : T x = μ • x) (hTy : T y = ν • y)
    (hne : μ ≠ ν) : ⟪x, y⟫_ℝ = 0 := by
  have hSym := hSymmetric x y
  rw [hTx, hTy, real_inner_smul_left, real_inner_smul_right] at hSym
  have hProduct : μ * ⟪x, y⟫_ℝ = ν * ⟪x, y⟫_ℝ := by
    simpa only [mul_comm] using hSym
  exact (mul_eq_mul_right_iff.mp hProduct).resolve_left hne
end PolyaBridge.SpectralMultiplicity
