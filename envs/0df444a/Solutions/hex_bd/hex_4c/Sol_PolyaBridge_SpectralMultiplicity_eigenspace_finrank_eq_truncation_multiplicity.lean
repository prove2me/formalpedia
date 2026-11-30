-- Prove2me | solution 1 for PolyaBridge.SpectralMultiplicity.eigenspace_finrank_eq_truncation_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:38.256913+00:00
-- url     : https://prove2.me/submissions/477af525-44e7-40d9-ac6e-cbf566a4f02f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_77.hex_8a.Thm_PolyaBridge_SpectralMultiplicity_eigenspace_eq_span_of_truncation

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
    {n : ℕ} (hn : 0 < n) (f : CompactSpectral.PositiveEigenFamily T n)
    {μ : ℝ} (hBelow : f.values (n - 1) < μ) :
    Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) =
      Nat.card {i : Fin n // f.values i = μ} := by
  classical
  rw [eigenspace_eq_span_of_truncation hSymmetric hn f hBelow, Nat.card_eq_fintype_card]
  apply finrank_span_eq_card
  exact f.orthonormal.linearIndependent.comp
    (fun i : {i : Fin n // f.values i = μ} => i.val) Subtype.val_injective
end PolyaBridge.SpectralMultiplicity
