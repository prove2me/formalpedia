-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.eigenfamily_value_eq_spectralEigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:26.955637+00:00
-- url     : https://prove2.me/submissions/36cfc8e7-8efb-4972-b8cf-3998d58f63eb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last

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
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution {T : H →L[ℝ] H} {n : ℕ}
    (f : CompactSpectral.PositiveEigenFamily T n) {i : ℕ} (hi : i < n) :
    CompactSpectral.spectralEigenvalue T (i + 1) = f.values i := by
  let g : CompactSpectral.PositiveEigenFamily T (i + 1) :=
    { vectors := f.vectors
      values := f.values
      orthogonal := fun k hk l hl => f.orthogonal k (by omega) l (by omega)
      eigenvector := fun k hk => f.eigenvector k (by omega)
      positive := fun k hk => f.positive k (by omega)
      maximal := fun k hk x hx => f.maximal k (by omega) x hx }
  simpa only [Nat.add_sub_cancel, g] using
    g.spectralEigenvalue_eq_last (by omega : 0 < i + 1)
end PolyaBridge.SpectralDiscrete
