-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_uniform_coefficient_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:10.991872+00:00
-- url     : https://prove2.me/submissions/d319fbe6-4455-4ab4-84c7-b91105fb8e36

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Theorems.hex_06.hex_01.Thm_UnitaryProducts_PaperProof_walk_c2_eq_paper
public import Theorems.hex_98.hex_6b.Thm_UnitaryProducts_PaperProof_walk_uniform_square_leading_terms
public import Theorems.hex_24.hex_e2.Thm_UnitaryProducts_Paper_frameBound_eq_closed
public import Theorems.hex_cf.hex_b6.Thm_UnitaryProducts_Paper_walk_constant_limit
public import Theorems.hex_ac.hex_04.Thm_UnitaryProducts_Prose_tendsto_frameBound_half_width
public import Theorems.hex_d9.hex_06.Thm_UnitaryProducts_Prose_tendsto_scaled_cot_half_width
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto (fun θ ↦ walkJRSFirst (2 * π - θ) * θ ^ 2) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun θ ↦ walkUniformSecond (2 * π - θ) * θ ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walkUniformSquare (2 * π - θ) * θ ^ 3) (𝓝[>] 0)
      (𝓝 (4 + π / 2)) := by
  obtain ⟨_, _, hS, _, _, _, _, _, _⟩ := walk_constant_limit
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  have hs : Tendsto (fun θ ↦ θ * walkLogSlope (2 * π - θ)) (𝓝[>] 0)
      (𝓝 (2 * π)) := by
    apply hS.congr'
    filter_upwards [hev] with θ hθ
    exact congrArg (θ * ·) (walkLogSlope_closed (by linarith [hθ.2, pi_pos])
      (by linarith [hθ.1]))
  have hn : Tendsto (fun θ ↦ θ * frameBound (2 * π - θ)) (𝓝[>] 0)
      (𝓝 (1 / (2 * π))) := by
    have hw : Tendsto (fun θ : ℝ ↦ 2 * π - θ) (𝓝[>] 0) (𝓝 (2 * π)) := by
      simpa using tendsto_const_nhds.sub hid
    have hh := (hid.sub ((hw.div_const 2).mul tendsto_scaled_cot_half_width)).div
      (hw.pow 2) (by positivity : (2 * π) ^ 2 ≠ 0)
    rw [show (0 - (2 * π / 2) * (-2)) / (2 * π) ^ 2 = 1 / (2 * π) by field_simp; ring] at hh
    apply hh.congr'
    filter_upwards [hev] with θ hθ
    rw [frameBound_eq_closed (by linarith [hθ.2, pi_pos]) (by linarith [hθ.1])]
    simp only [Pi.div_apply]
    ring
  have hc : Tendsto (fun θ ↦ θ *
      (frameBound (2 * π - θ) - frameBound ((2 * π - θ) / 2) / 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * π))) := by
    have hh := hn.sub ((hid.mul tendsto_frameBound_half_width).div_const 2)
    simp only [zero_mul, zero_div, sub_zero] at hh
    simpa only [mul_sub, mul_div_assoc] using hh
  refine ⟨?_, ?_, ?_⟩
  · have hh := (hc.const_mul 2).mul hs
    rw [show 2 * (1 / (2 * π)) * (2 * π) = 2 by field_simp] at hh
    simpa only [walkJRSFirst, sq, mul_assoc, mul_comm, mul_left_comm] using hh
  · have hh := ((hid.div_const 24).add hn).mul hs
    rw [show (0 / 24 + 1 / (2 * π)) * (2 * π) = 1 by field_simp; ring] at hh
    convert hh using 1
    exact funext fun θ ↦ by dsimp [walkUniformSecond]; ring
  · obtain ⟨_, _, h₁, h₂, h₃⟩ := walk_uniform_square_leading_terms
    -- The first summand is of order `θ⁻²`, so it contributes `0` at order `θ⁻³`.
    have h₁' := hid.mul h₁
    rw [zero_mul] at h₁'
    have hh := (h₁'.add h₂).add h₃
    rw [show 0 + π / 2 + 4 = 4 + π / 2 by ring] at hh
    apply hh.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    rw [walk_c2_eq_paper hw0 hw]
    ring
end UnitaryProducts.PaperProof
