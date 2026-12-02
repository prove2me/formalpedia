-- Prove2me | solution 1 for UnitaryProducts.Paper.unit_step_comparison_exact_of_sharpFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:11.560645+00:00
-- url     : https://prove2.me/submissions/eb9cf04d-691d-4333-8240-f03dae69033f

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp
public import Theorems.hex_b4.hex_42.Thm_UnitaryProducts_Prose_localSteps_isHermitian_sharpFamily
public import Theorems.hex_4a.hex_9a.Thm_UnitaryProducts_Prose_localSteps_hasDerivAt_sharpEvolution
public import Theorems.hex_a2.hex_4f.Thm_UnitaryProducts_Prose_localSteps_pieceProduct_sharpFamily
public import Theorems.hex_d7.hex_a8.Thm_UnitaryProducts_Paper_sum_sq_div_eq
public import Theorems.hex_6f.hex_24.Thm_UnitaryProducts_Paper_entry_rounding_obstruction
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
namespace UnitaryProducts.Paper
end UnitaryProducts.Paper
namespace UnitaryProducts.Prose
open UnitaryProducts.Paper
end UnitaryProducts.Prose
namespace UnitaryProducts.Paper
open UnitaryProducts.Prose
private theorem smul_sharpZ (c : ℝ) :
    c • Matrix.diagonal ![(1 : ℂ), -1] = Matrix.diagonal ![(c : ℂ), -(c : ℂ)] := by
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.real_smul]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose
namespace UnitaryProducts.Paper
theorem _root_.solution {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    ‖(unitProduct (fun s ↦ (T / N) • sharpFamily s) N).1 -
        UnitaryProducts.evol (sharpFamily 1) (-(T / (2 * N))) * U T *
          UnitaryProducts.evol (sharpFamily 0) (T / (2 * N))‖ =
      2 * |Real.sin (T / (12 * N ^ 2))| ∧
    ‖(unitProduct (fun s ↦ (T / N) • sharpFamily s) N).1 - U T‖ =
      2 * |Real.sin (T / (4 * N) - T / (12 * N ^ 2))| := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  -- Step 1: W_N is the phase e^{-iaZ}.
  have hW : (unitProduct (fun s ↦ (T / N) • sharpFamily s) N).1 =
      UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1])
        (T / 3 - T / (2 * N) + T / (6 * N ^ 2)) := by
    rw [unitProduct, localSteps_pieceProduct_sharpFamily, ← Finset.mul_sum, sum_sq_div_eq hN]
    field_simp
  -- Step 1: U(T) = e^{-i(T/3)Z}, by uniqueness against the explicit evolution.
  have hUT : U T = UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (T / 3) := by
    obtain ⟨hUc, hU0, -, S, hS, hUd⟩ := hU
    have hV := localSteps_hasDerivAt_sharpEvolution hT.ne'
    have heq := UnitaryProducts.evolution_eq_of_solves_off_countable (T := T) S ∅ hS
      countable_empty (fun t _ ↦ localSteps_isHermitian_sharpFamily (t / T)) hUc
      (fun t _ ↦ (hV t).continuousAt.continuousWithinAt) hU0
      (by simp [UnitaryProducts.evol_zero])
      (fun t ht htS ↦ hUd t (Ioo_subset_Icc_self ht) htS)
      (fun t _ _ ↦ (hV t).hasDerivWithinAt) ⟨hT.le, le_rfl⟩
    exact heq.trans (by congr 1; field_simp)
  -- Step 2: the phases.
  have h1 : UnitaryProducts.evol (sharpFamily 1) (-(T / (2 * N))) =
      UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (-(T / (2 * N))) := by
    rw [sharpFamily, localSteps_evol_smul_sharp, one_pow, mul_one]
  have h0 : UnitaryProducts.evol (sharpFamily 0) (T / (2 * N)) = 1 := by
    rw [sharpFamily, localSteps_evol_smul_sharp, zero_pow two_ne_zero, mul_zero,
      UnitaryProducts.evol_zero]
  -- e^{-ixZ} = e^{-i diag(x,-x)}, the form of `entry_rounding_obstruction`.
  have hdiag : ∀ x : ℝ, UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) x =
      UnitaryProducts.evol (Matrix.diagonal ![(x : ℂ), -(x : ℂ)]) 1 := by
    intro x
    rw [← smul_sharpZ, localSteps_evol_smul_sharp, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hW, hUT, h1, h0, mul_one, ← UnitaryProducts.evol_add, hdiag, hdiag,
      entry_rounding_obstruction, one_mul]
    congr 3
    field_simp
    ring
  · rw [hW, hUT, hdiag, hdiag, entry_rounding_obstruction, one_mul,
      show (T / 3 - T / (2 * N) + T / (6 * N ^ 2) - T / 3) / 2 =
        -(T / (4 * N) - T / (12 * N ^ 2)) by field_simp; ring,
      Real.sin_neg, abs_neg]
end UnitaryProducts.Paper
