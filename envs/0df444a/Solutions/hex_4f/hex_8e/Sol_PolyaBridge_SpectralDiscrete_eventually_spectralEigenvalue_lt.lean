-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.eventually_spectralEigenvalue_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:30.109909+00:00
-- url     : https://prove2.me/submissions/a39eef22-abf5-4683-a267-ff001f4b5c77

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_c0.hex_5b.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_mem_threshold_iff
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
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution {s : ℝ} (hs : 0 < s) :
    ∀ᶠ j : ℕ in atTop, CompactSpectral.spectralEigenvalue T j < s := by
  obtain ⟨N, hN⟩ := spectralThreshold_card_bound hCompact hs
  refine eventually_atTop.2 ⟨N + 1, ?_⟩
  intro j hj
  have hjPos : 0 < j := by omega
  obtain ⟨f⟩ := CompactSpectral.exists_positive_eigenfamily
    hCompact hSymmetric hPositive hInfinite j
  by_contra hlt
  have hmem : s ∈ CompactSpectral.SpectralThreshold T j :=
    (f.mem_threshold_iff hjPos).mpr ⟨hs, le_of_not_gt hlt⟩
  have hbound := hN j hmem
  omega
end PolyaBridge.SpectralDiscrete
