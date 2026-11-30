-- Prove2me | solution 1 for ALCS.small_Phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:29.165136+00:00
-- url     : https://prove2.me/submissions/2363fb40-ba67-4a3a-8673-d7cbd388d3ec

module
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
public import Theorems.hex_70.hex_00.Thm_ALCS_zero_class
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
namespace ALCS
theorem _root_.solution [CompleteSpace X] [CompleteSpace U] (S : ALCS 𝕜 X U ∞)
    (u : Lp U ∞ muPlus) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ r, 0 ≤ r → r < η → ∀ v : Lp U ∞ muPlus, ‖v‖ ≤ ‖u‖ → ‖S.Φ r v‖ < ε := by
  -- `κ(r) = ‖Φ r‖ < ε / (‖u‖ + 1)` for `r ∈ [0, η)`
  have hz : Tendsto (fun t => ‖S.Φ t‖) (𝓝[≥] 0) (𝓝 0) := S.zero_class
  obtain ⟨η, hη, hκ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hz (ε / (‖u‖ + 1)) (by positivity)
  refine ⟨η, hη, fun r hr hrη v hv => ?_⟩
  have h1 := hκ (Set.mem_Ici.2 hr)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]; exact hrη)
  have h2 : ‖S.Φ r‖ < ε / (‖u‖ + 1) := by simpa using h1
  have h3 : ‖S.Φ r‖ * (‖u‖ + 1) < ε := (lt_div_iff₀ (by positivity)).1 h2
  -- `‖Φ r v‖ ≤ κ(r) ‖v‖`
  calc ‖S.Φ r v‖ ≤ ‖S.Φ r‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖S.Φ r‖ * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε := h3
end ALCS
