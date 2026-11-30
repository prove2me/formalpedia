-- Prove2me | solution 1 for LevelTowerAlt.LocFin.unif_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:16.525396+00:00
-- url     : https://prove2.me/submissions/4f64fb66-cb11-4d05-8b72-285c1c957842

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
namespace LevelTowerAlt.LocFin
theorem _root_.solution (S0 : Matrix (Fin N) (Fin N) ℝ) (h0 : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ S0 *ᵥ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in 𝓝 S0, ∀ x : Fin N → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x := by
  have hc : Continuous fun z : (ℝ × Matrix (Fin N) (Fin N) ℝ) × (Fin N → ℝ) =>
      z.2 ⬝ᵥ z.1.2 *ᵥ z.2 - z.1.1 * (z.2 ⬝ᵥ z.2) :=
    (continuous_snd.dotProduct ((continuous_snd.comp continuous_fst).matrix_mulVec continuous_snd)).sub
      ((continuous_fst.comp continuous_fst).mul (continuous_snd.dotProduct continuous_snd))
  have h1 := (isCompact_sphere (0 : Fin N → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := ((0 : ℝ), S0)) (P := fun p x => 0 < x ⬝ᵥ p.2 *ᵥ x - p.1 * (x ⬝ᵥ x)) (fun y hy => by
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy
      refine hc.continuousAt.eventually (lt_mem_nhds ?_)
      simpa using h0 y hy0)
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ S in 𝓝 S0, ∀ x ∈ Metric.sphere (0 : Fin N → ℝ) 1,
      0 < x ⬝ᵥ S *ᵥ x - c * (x ⬝ᵥ x) := h1.curry_nhds.filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc1, hc0⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨c, hc0, hc1.mono fun S hS x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h3 := hS (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  have h4 : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ * (x ⬝ᵥ S *ᵥ x - c * (x ⬝ᵥ x)) := by linarith
  have h5 := (mul_pos_iff_of_pos_left (by positivity)).1 h4
  linarith
end LevelTowerAlt.LocFin
