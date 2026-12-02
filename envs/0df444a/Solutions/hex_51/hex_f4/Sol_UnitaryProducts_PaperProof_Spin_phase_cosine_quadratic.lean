-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.phase_cosine_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:47.39722+00:00
-- url     : https://prove2.me/submissions/81133c4a-fb3d-460b-b52b-1ce02d4a5be6

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_a8.hex_df.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_limit
public import Theorems.hex_96.hex_89.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_tendsto_zero
public import Theorems.hex_f9.hex_d7.Thm_UnitaryProducts_PaperProof_Spin_scaled_sin_limit
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (θ : ℝ) :
    (fun n : ℕ ↦ 1 - Real.cos (Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by
  let ζ := fun n : ℕ ↦ Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2
  have hd : Tendsto (fun n ↦ ζ n / 2) atTop (𝓝 0) := by
    simpa [ζ] using (phase_defect_tendsto_zero pi_pos θ).div_const 2
  have hnd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ζ n / 2))
      atTop (𝓝 ((θ ^ 2 / (4 * π)) / 2)) := by
    convert (phase_defect_limit pi_pos θ).div_const 2 using 1
    funext n
    dsimp [ζ]
    ring
  have hs := ((scaled_sin_limit hd hnd).pow 2).const_mul 2
  apply Asymptotics.isBigO_of_div_tendsto_nhds ?_ (2 * ((θ ^ 2 / (4 * π)) / 2) ^ 2) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hn0]
  · apply hs.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hc : 1 - Real.cos (ζ n) = 2 * Real.sin (ζ n / 2) ^ 2 := by
      have hh := Real.cos_two_mul (ζ n / 2)
      have ht := Real.sin_sq_add_cos_sq (ζ n / 2)
      rw [show 2 * (ζ n / 2) = ζ n by ring] at hh
      linear_combination -hh - 2 * ht
    change 2 * ((n : ℝ) * Real.sin (ζ n / 2)) ^ 2 =
      (1 - Real.cos (ζ n)) / ((n : ℝ)⁻¹ ^ 2)
    rw [hc]
    field_simp
end UnitaryProducts.PaperProof.Spin
