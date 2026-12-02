-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_axis_norm_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:46.119002+00:00
-- url     : https://prove2.me/submissions/a6a345a9-6c98-41d1-a812-5c5a71829420

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_89.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_norm_Z
public import Theorems.hex_f9.hex_d7.Thm_UnitaryProducts_PaperProof_Spin_scaled_sin_limit
public import Theorems.hex_3d.hex_39.Thm_UnitaryProducts_PaperProof_Spin_axis_angle_limit
public import Theorems.hex_72.hex_ff.Thm_UnitaryProducts_PaperProof_Spin_scaled_cos_sub_one_limit
public import Theorems.hex_51.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_phase_cosine_quadratic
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
    let ζ := fun n : ℕ ↦ Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2
    let α := fun n : ℕ ↦ θ / (2 * n)
    let β := fun n : ℕ ↦ Real.arctan (θ / (π * n))
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖xz (Real.cos (α n)) (-Real.sin (α n)) -
      (Real.cos (ζ n) : ℂ) • xz (Real.cos (β n)) (-Real.sin (β n))‖)
      atTop (𝓝 ((π - 2) * |θ| / (2 * π))) := by
  intro ζ α β
  have hα : Tendsto α atTop (𝓝 0) := by
    simpa [α, div_div] using tendsto_const_div_atTop_nhds_zero_nat (θ / 2)
  have hnα : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop (𝓝 (θ / 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [α]
    field_simp
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hh := (Real.continuous_arctan.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (θ / π))
    simpa [β, div_div, Function.comp_def] using hh
  have hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 (θ / π)) := by
    have hh := hnα.sub (axis_angle_limit θ)
    convert hh using 1
    · funext n
      dsimp [α, β]
      ring
    · congr 1
      field_simp
      ring
  have hcα := scaled_cos_sub_one_limit hα hnα
  have hcβ := scaled_cos_sub_one_limit hβ hnβ
  have hbound := ((phase_cosine_quadratic θ).mul
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)).neg_left
  have hscaled : (fun n : ℕ ↦ (n : ℝ) * (Real.cos (ζ n) - 1))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    apply hbound.congr
    · intro n
      dsimp [ζ]
      ring
    · intro n
      by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · field_simp
  have hcζ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.cos (ζ n) - 1))
      atTop (𝓝 0) := hscaled.trans_tendsto (by
    simpa only [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hcβ0 : Tendsto (fun n ↦ Real.cos (β n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hβ
  have hsβ0 : Tendsto (fun n ↦ Real.sin (β n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hβ
  have hx := (hcα.sub hcβ).sub (hcζ.mul hcβ0)
  have hz := ((scaled_sin_limit hβ hnβ).sub (scaled_sin_limit hα hnα)).add
    (hcζ.mul hsβ0)
  have hv := (hx.smul_const X).add (hz.smul_const Z)
  have hh := hv.norm
  simp only [sub_zero, zero_mul, add_zero, zero_smul, zero_add,
    norm_smul, Real.norm_eq_abs, norm_Z, mul_one] at hh
  have habs : |θ / π - θ / 2| = (π - 2) * |θ| / (2 * π) := by
    rw [show θ / π - θ / 2 = -((π - 2) * θ / (2 * π)) by field_simp; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos (by linarith [pi_gt_three] : 0 < π - 2),
      abs_of_pos (by positivity : 0 < 2 * π)]
  rw [habs] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have he : ((n : ℝ) * (Real.cos (α n) - 1) - n * (Real.cos (β n) - 1) -
        n * (Real.cos (ζ n) - 1) * Real.cos (β n)) • X +
      (n * Real.sin (β n) - n * Real.sin (α n) +
        n * (Real.cos (ζ n) - 1) * Real.sin (β n)) • Z =
      (n : ℝ) • (xz (Real.cos (α n)) (-Real.sin (α n)) -
        (Real.cos (ζ n) : ℂ) • xz (Real.cos (β n)) (-Real.sin (β n))) := by
    ext i j
    simp [xz, Complex.real_smul]
    ring
  dsimp only
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
end UnitaryProducts.PaperProof.Spin
