-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCellMultiplier_eq_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:56.295549+00:00
-- url     : https://prove2.me/submissions/6de64263-20c3-4d18-b18f-3d32be44cdf9

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_8b.hex_00.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_derivative
public import Theorems.hex_a7.hex_b6.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_endpoints
public import Theorems.hex_4e.hex_ca.Thm_UnitaryProducts_Paper_corrector_entry_solutions
public import Theorems.hex_a7.hex_c3.Thm_UnitaryProducts_Paper_corrector_entry_solutions_zero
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
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) (a : ℂ)
    (y : ℝ → ℂ) (hy : ∀ t : ℝ, HasDerivAt y ((t : ℂ)*a-I*x*y t) t)
    (hi : y (-1/2) = (frameMult x : ℂ)*a) (τ : ℝ) :
    y τ = closedCellMultiplier τ x * a := by
  by_cases hx₀ : x = 0
  · subst x
    have h := (corrector_entry_solutions_zero a y (by simpa using hy)).1
    have hleft := h (-1/2)
    rw [hi] at hleft
    norm_num [frameMult] at hleft
    rw [h τ, closedCellMultiplier, if_pos rfl]
    linear_combination -hleft
  · let z : ℝ → ℂ := fun t ↦ closedCellMultiplier t x * a
    have hz (t : ℝ) : HasDerivAt z ((t : ℂ)*a-I*x*z t) t := by
      refine ((closedCellMultiplier_derivative x t).mul_const a).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      dsimp [z]
      ring
    have hzi : z (-1/2) = (frameMult x : ℂ)*a := by
      exact congrArg (· * a) (closedCellMultiplier_endpoints hx).2
    obtain ⟨_, hall, _, _⟩ := corrector_entry_solutions hx₀ a
    obtain ⟨c, hc⟩ := hall y hy
    obtain ⟨c', hc'⟩ := hall z hz
    have he : y (-1/2) = z (-1/2) := hi.trans hzi.symm
    rw [hc, hc'] at he
    have hc_eq : c = c' :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel he)
    change y τ = z τ
    rw [hc, hc', hc_eq]
end UnitaryProducts.PaperProof
