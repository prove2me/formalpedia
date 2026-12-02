-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_residual_step_of_profile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:29.899407+00:00
-- url     : https://prove2.me/submissions/8d07a6f8-ca95-447c-b28a-e83544edfd3e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_cd.hex_1a.Thm_UnitaryProducts_PaperProof_uniform_even_integral
public import Theorems.hex_65.hex_a9.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_continuous
public import Theorems.hex_2b.hex_50.Thm_UnitaryProducts_PaperProof_uniform_residual_profile_integral
public import Theorems.hex_9e.hex_46.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_switches_countable
public import Theorems.hex_b8.hex_bf.Thm_UnitaryProducts_Paper_UnitStepsProse_local_clock_weight_integrable
public import Theorems.hex_99.hex_3f.Thm_UnitaryProducts_Paper_UnitStepsProse_meshInterval_eq
public import Theorems.hex_46.hex_35.Thm_UnitaryProducts_Paper_mesh_subset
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℝ} {N j : ℕ} (hj : j < N)
    (R : ℝ → 𝕄) (hmR : AEStronglyMeasurable R (volume.restrict (Icc (0 : ℝ) 1)))
    (L M c₀ : ℝ)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      (N : ℝ) * s + 1 / 2 ≠ (clock (N * s) : ℝ) →
      ‖R s‖ ≤ T / (N : ℝ) ^ 2 *
        (M * ((N : ℝ) * s - clock (N * s)) ^ 2 / 2 +
          |(N : ℝ) * s - clock (N * s)| *
            (c₀ + ((N : ℝ) * s - clock (N * s)) ^ 2 / 2) * (T / N) * L ^ 2)) :
    IntervalIntegrable R volume ((j : ℝ)/N) (((j : ℝ)+1)/N) ∧
    (∫ s in (j : ℝ)/N..((j : ℝ)+1)/N, ‖R s‖) ≤
      T/(N:ℝ)^3 * (M/24+(c₀/4+1/64)*(T/N)*L^2) := by
  let a : ℝ := (j:ℝ)/N
  let b : ℝ := ((j:ℝ)+1)/N
  let f := fun t : ℝ ↦ M*t^2/2 + |t| *(c₀+t^2/2)*((T/N)*L^2)
  let B := fun s ↦ f |((N : ℝ) * s - clock (N * s))|
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hab : a ≤ b := by dsimp [a,b]; gcongr; linarith
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := by
    rw [← meshInterval_eq hj]; exact mesh_subset
  have hf : IntervalIntegrable f volume 0 (1/2) :=
    (by fun_prop : Continuous f).intervalIntegrable _ _
  have hiB : IntervalIntegrable B volume a b := local_clock_weight_integrable hf
  have hmR' := AEStronglyMeasurable.mono_set
    (uIoc_subset_uIcc.trans ((uIcc_of_le hab).subset.trans hsub)) hmR
  have hbound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖R s‖ ≤ T/(N:ℝ)^2*B s := by
    have hreg := (clock_switches_countable N).ae_notMem volume
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hreg] with s hs hreg
    exact (hp s (hsub hs) hreg).trans_eq (by simp only [B, f, abs_abs, sq_abs, mul_assoc])
  have hiR := (hiB.const_mul (T/(N:ℝ)^2)).mono_fun' hmR'
    (ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset) hbound)
  refine ⟨hiR, ?_⟩
  have hh := intervalIntegral.integral_mono_ae_restrict hab hiR.norm
    (hiB.const_mul (T/(N:ℝ)^2)) hbound
  rw [intervalIntegral.integral_const_mul,
    uniform_clock_integral_continuous (j := j) (f := f) (by fun_prop)] at hh
  apply hh.trans_eq
  have hp := uniform_residual_profile_integral M c₀ ((T/N)*L^2)
  rw [uniform_even_integral (by fun_prop)
    (fun t ↦ by simp only [neg_sq, abs_neg])] at hp
  convert congrArg (fun x ↦ T/(N:ℝ)^3 * x) hp using 1 <;> ring
end UnitaryProducts.PaperProof
