-- Prove2me | solution 1 for ALCS.tendsto_Phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:15.298223+00:00
-- url     : https://prove2.me/submissions/f479ddcc-c650-4347-b832-fdf3a208192c

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
public import Theorems.hex_41.hex_91.Thm_ALCS_causality
public import Theorems.hex_30.hex_8b.Thm_ALCS_concat_truncate
public import Theorems.hex_8e.hex_0a.Thm_ALCS_norm_Phi_mono
public import Theorems.hex_37.hex_a6.Thm_ALCS_tendsto_norm_truncate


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
theorem _root_.solution (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun t => S.Φ t u) (𝓝[≥] 0) (𝓝 0) := by
  have hbound : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ‖S.Φ t u‖ ≤ ‖S.Φ 1‖ * ‖truncate t u‖ := by
    have h1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ≤ 1 :=
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1] with t ht0 ht1
    -- causality: `Φ t u = Φ t (u ⋄_t 0)`
    rw [← S.causality t ht0 u 0 (truncate t u) (concat_truncate t u)]
    calc
      ‖S.Φ t (truncate t u)‖ ≤ ‖S.Φ t‖ * ‖truncate t u‖ := (S.Φ t).le_opNorm _
      _ ≤ ‖S.Φ 1‖ * ‖truncate t u‖ :=
        mul_le_mul_of_nonneg_right (S.norm_Phi_mono ht0 ht1) (norm_nonneg _)
  have hlim : Tendsto (fun t => ‖S.Φ 1‖ * ‖truncate t u‖) (𝓝[≥] 0) (𝓝 0) := by
    simpa using ((tendsto_norm_truncate hp u).mono_left nhdsWithin_le_nhds).const_mul ‖S.Φ 1‖
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim)
end ALCS
