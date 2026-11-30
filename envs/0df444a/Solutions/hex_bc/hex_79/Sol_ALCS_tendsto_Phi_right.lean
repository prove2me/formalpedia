-- Prove2me | solution 1 for ALCS.tendsto_Phi_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:16.851599+00:00
-- url     : https://prove2.me/submissions/588c2f82-d26d-46a7-b8a8-aebcb9da6f8c

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
public import Theorems.hex_59.hex_e4.Thm_ALCS_tendsto_Phi_zero
public import Theorems.hex_3e.hex_dc.Thm_ALCS_exists_shift


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
namespace ALCS
theorem _root_.solution (hp : p ≠ ∞) (u : Lp U p muPlus) (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun h => S.Φ (τ + h) u) (𝓝[≥] 0) (𝓝 (S.Φ τ u)) := by
  obtain ⟨u₁, -, hcat⟩ := exists_shift τ hτ u
  have heq : ∀ᶠ h in 𝓝[≥] (0 : ℝ), S.T h (S.Φ τ u) + S.Φ h u₁ = S.Φ (τ + h) u := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (S.composition τ h hτ hh u u₁ u hcat).symm
  have hlim : Tendsto (fun h => S.T h (S.Φ τ u) + S.Φ h u₁) (𝓝[≥] 0) (𝓝 (S.Φ τ u + 0)) :=
    (S.T_cont (S.Φ τ u)).add (S.tendsto_Phi_zero hp u₁)
  rw [add_zero] at hlim
  exact hlim.congr' heq
end ALCS
