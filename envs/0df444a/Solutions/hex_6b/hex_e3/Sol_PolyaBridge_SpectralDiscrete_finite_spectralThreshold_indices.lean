-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.finite_spectralThreshold_indices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:44.267018+00:00
-- url     : https://prove2.me/submissions/2d934272-857f-410b-8656-a33a3c17d0c6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f3.hex_f7.Thm_PolyaBridge_SpectralDiscrete_spectralThreshold_card_bound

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
theorem _root_.solution {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    Set.Finite {j : ℕ | s ∈ CompactSpectral.SpectralThreshold T j} := by
  obtain ⟨N, hN⟩ := spectralThreshold_card_bound hCompact hs
  exact (Set.finite_le_nat N).subset fun j hj => hN j hj
end PolyaBridge.SpectralDiscrete
