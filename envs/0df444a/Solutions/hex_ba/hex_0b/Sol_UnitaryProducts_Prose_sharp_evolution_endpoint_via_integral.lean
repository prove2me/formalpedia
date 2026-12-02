-- Prove2me | solution 1 for UnitaryProducts.Prose.sharp_evolution_endpoint_via_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:05.609515+00:00
-- url     : https://prove2.me/submissions/9c7ca555-3747-4979-955e-5e075569b408

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Theorems.hex_e5.hex_a6.Thm_UnitaryProducts_Prose_integral_quadratic_clock
public import Theorems.hex_4a.hex_9a.Thm_UnitaryProducts_Prose_localSteps_hasDerivAt_sharpEvolution
public import Theorems.hex_b4.hex_42.Thm_UnitaryProducts_Prose_localSteps_isHermitian_sharpFamily
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {T : ℝ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    U T = evol (Matrix.diagonal ![(1 : ℂ), -1]) (T / 3) := by
  have hscalar (t : ℝ) : (∫ s in (0 : ℝ)..t, (s / T) ^ 2) = t ^ 3 / (3 * T ^ 2) := by
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    field_simp
  have hV (t : ℝ) :
      HasDerivAt
        (fun t ↦ evol (Matrix.diagonal ![(1 : ℂ), -1])
          (∫ s in (0 : ℝ)..t, (s / T) ^ 2))
        (-I • (sharpFamily (t / T) *
          evol (Matrix.diagonal ![(1 : ℂ), -1])
            (∫ s in (0 : ℝ)..t, (s / T) ^ 2))) t := by
    simpa only [hscalar] using localSteps_hasDerivAt_sharpEvolution hT.ne' t
  obtain ⟨hUc, hU0, -, S, hS, hUd⟩ := hU
  have heq := UnitaryProducts.evolution_eq_of_solves_off_countable (T := T) S ∅ hS
    countable_empty (fun t _ ↦ localSteps_isHermitian_sharpFamily (t / T)) hUc
    (fun t _ ↦ (hV t).continuousAt.continuousWithinAt) hU0
    (by simp [UnitaryProducts.evol_zero])
    (fun t ht htS ↦ hUd t (Ioo_subset_Icc_self ht) htS)
    (fun t _ _ ↦ (hV t).hasDerivWithinAt) ⟨hT.le, le_rfl⟩
  rw [heq]
  dsimp only
  rw [integral_quadratic_clock]
end UnitaryProducts.Prose
