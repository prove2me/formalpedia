-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_clock_integral_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:29.948439+00:00
-- url     : https://prove2.me/submissions/8d581ca8-7edd-4842-b8fd-a27d6103eb8f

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
public import Theorems.hex_fd.hex_7a.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_full
public import Theorems.hex_fc.hex_a0.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_periodic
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
theorem _root_.solution {N j : ℕ} {f : ℝ → ℝ}
    (hc : Continuous f) :
    (∫ s in (j : ℝ)/N..((j : ℝ)+1)/N, f |((N : ℝ) * s - clock (N * s))|) =
      (2/N)*(∫ t in (0 : ℝ)..(1/2), f t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let g := fun t : ℝ ↦ f |t|
  have hgc : Continuous g := hc.comp continuous_abs
  have hge : ∀ t, g (-t) = g t := fun t ↦ congrArg f (abs_neg t)
  have hp := (clock_error_periodic.comp f).intervalIntegral_add_eq (j : ℝ) (-(1 / 2))
  norm_num only [Function.comp_apply, abs_sub_comm, neg_div, neg_add_eq_sub] at hp
  have hfull := (uniform_clock_integral_full (N := 1) (by omega) 0 hgc hge).1
  have hg : (∫ t in (0 : ℝ)..(1 / 2), g t) = ∫ t in (0 : ℝ)..(1 / 2), f t :=
    intervalIntegral.integral_congr fun t ht ↦
      congrArg f (abs_of_nonneg ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)) ▸ ht).1)
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ f |t - clock t|) hn]
  simp only [mul_div_cancel₀ _ hn, hp]
  norm_num only [Nat.cast_one, Int.cast_zero, zero_sub, zero_add, div_one, one_mul] at hfull
  rw [hfull, uniform_even_integral hgc hge, hg]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring
end UnitaryProducts.PaperProof
