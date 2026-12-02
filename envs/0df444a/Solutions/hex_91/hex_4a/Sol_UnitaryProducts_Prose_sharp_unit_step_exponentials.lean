-- Prove2me | solution 1 for UnitaryProducts.Prose.sharp_unit_step_exponentials
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:00.950161+00:00
-- url     : https://prove2.me/submissions/d44ebfff-b133-49b0-99c4-48e8f90beb59

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_39.hex_c4.Thm_UnitaryProducts_Prose_sharp_evolution_endpoint
public import Theorems.hex_d7.hex_a8.Thm_UnitaryProducts_Paper_sum_sq_div_eq
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp
public import Theorems.hex_a2.hex_4f.Thm_UnitaryProducts_Prose_localSteps_pieceProduct_sharpFamily
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {N : ℕ} (hN : 0 < N)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / N)) U 0 N) :
    (unitProduct sharpFamily N).1 = evol (Matrix.diagonal ![(1 : ℂ), -1])
      (∑ j ∈ Finset.range N, ((j : ℝ) / N)^2) ∧
    (unitProduct sharpFamily N).1 = evol (Matrix.diagonal ![(1 : ℂ), -1])
      (((N : ℝ) - 1) * (2 * N - 1) / (6 * N)) ∧
    evol (sharpFamily 1) (-(1 / 2)) * U N * evol (sharpFamily 0) (1 / 2) =
      evol (Matrix.diagonal ![(1 : ℂ), -1]) ((N : ℝ) / 3 - 1 / 2) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hprod : (unitProduct sharpFamily N).1 =
      evol (Matrix.diagonal ![(1 : ℂ), -1])
        (∑ j ∈ Finset.range N, ((j : ℝ) / N)^2) := by
    simpa only [div_self hn, one_smul, one_mul, unitProduct] using
      localSteps_pieceProduct_sharpFamily (N : ℝ) N N
  refine ⟨hprod, ?_, ?_⟩
  · rw [hprod, sum_sq_div_eq hN]
    congr 1
    field_simp
    ring
  · rw [sharp_evolution_endpoint (by exact_mod_cast hN) hU]
    have h1 : evol (sharpFamily 1) (-(1 / 2)) =
        evol (Matrix.diagonal ![(1 : ℂ), -1]) (-(1 / 2)) := by
      rw [sharpFamily, localSteps_evol_smul_sharp, one_pow, mul_one]
    have h0 : evol (sharpFamily 0) (1 / 2) = 1 := by
      rw [sharpFamily, localSteps_evol_smul_sharp, zero_pow two_ne_zero, mul_zero, evol_zero]
    rw [h1, h0, mul_one, ← evol_add]
    congr 1
    ring
end UnitaryProducts.Prose
