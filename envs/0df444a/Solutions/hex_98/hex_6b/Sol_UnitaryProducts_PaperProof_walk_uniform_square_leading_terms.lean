-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_uniform_square_leading_terms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:13.473975+00:00
-- url     : https://prove2.me/submissions/f36dc406-f3f2-450f-b2c8-b5dbdf0c4770

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Theorems.hex_21.hex_c4.Thm_UnitaryProducts_PaperProof_uniform_c0_c1_div_frame_limits
public import Theorems.hex_2b.hex_71.Thm_UnitaryProducts_PaperProof_tendsto_gap_div_cos
public import Theorems.hex_cf.hex_b6.Thm_UnitaryProducts_Paper_walk_constant_limit
public import Theorems.hex_85.hex_16.Thm_UnitaryProducts_Prose_free_arc_reflections
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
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
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let S : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    (∀ θ : ℝ, π ^ 2 - (2 * π - θ) ^ 2 / 4 = (θ / 2) * (2 * π - θ / 2)) ∧
    Tendsto (fun θ ↦ (π ^ 2 - (2 * π - θ) ^ 2 / 4) / θ) (𝓝[>] 0) (𝓝 π) ∧
    Tendsto (fun θ ↦ θ ^ 2 * (1 / (24 * Real.cos ((2 * π - θ) / 4) ^ 2))) (𝓝[>] 0)
      (𝓝 (2 / 3)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (((N (2 * π - θ) - N ((2 * π - θ) / 2) / 2) / 4 + 1 / 64) *
      S (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (π / 2)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * ((1 + S (2 * π - θ)) /
      (2 * (π ^ 2 - (2 * π - θ) ^ 2 / 4) * Real.cos ((2 * π - θ) / 4)))) (𝓝[>] 0) (𝓝 4) := by
  intro N S
  obtain ⟨_, _, hS, _, _, _, _, _, _⟩ := Paper.walk_constant_limit
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR := tendsto_gap_div_cos
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  refine ⟨fun θ ↦ by ring, ?_, ?_, ?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := 2 * π)).sub (hid.div_const 2)).div_const 2
    rw [show (2 * π - 0 / 2) / 2 = π by ring] at h
    apply h.congr'
    filter_upwards [hev] with θ hθ
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    field_simp
    ring
  · have h := (hR.pow 2).div_const 24
    rw [show (4 : ℝ) ^ 2 / 24 = 2 / 3 by norm_num] at h
    simpa only [div_pow, div_div, mul_one_div, mul_comm] using h
  · have h := (hS.pow 2).mul uniform_c0_c1_div_frame_limits.2.1
    rw [show (2 * π) ^ 2 * (1 / (8 * π)) = π / 2 by field_simp; norm_num] at h
    convert h using 1
    exact funext fun θ ↦ by dsimp [N, S]; ring
  · have h3 : Tendsto (fun θ : ℝ ↦ 1 / (2 * π - θ / 2)) (𝓝[>] 0) (𝓝 (1 / (2 * π - 0 / 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (hid.div_const 2)) (by simp [pi_ne_zero])
    have h := ((hid.add hS).mul hR).mul h3
    rw [show (0 + 2 * π) * 4 * (1 / (2 * π - 0 / 2)) = 4 by field_simp; ring] at h
    apply h.congr'
    filter_upwards [hev] with θ hθ
    have hsin : 0 < Real.sin (θ / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
    have hc : Real.cos ((2 * π - θ) / 4) ≠ 0 := by
      rw [(free_arc_reflections θ).2.1]; exact hsin.ne'
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    have hd : 2 * π - θ / 2 ≠ 0 := by linarith [hθ.2, pi_pos]
    rw [show π ^ 2 - (2 * π - θ) ^ 2 / 4 = (θ / 2) * (2 * π - θ / 2) by ring]
    dsimp only [S]
    generalize (if 2 * π - θ = 0 then (1 : ℝ) else (2 * π - θ) / 2 / Real.sin ((2 * π - θ) / 2)) = σ
    field_simp
end UnitaryProducts.PaperProof
