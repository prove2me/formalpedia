-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCellMultiplier_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:04.254833+00:00
-- url     : https://prove2.me/submissions/bd5bbbb0-3910-4b2d-9252-e079dcc29b6d

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_62.hex_cd.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_eq_solution
public import Theorems.hex_4e.hex_ca.Thm_UnitaryProducts_Paper_corrector_entry_solutions
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
public import Theorems.hex_fa.hex_5f.Thm_UnitaryProducts_Separation_zero_or_sin_half_ne_zero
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
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    closedCellMultiplier (1 / 2) x = (frameMult x : ℂ) ∧
      closedCellMultiplier (-1 / 2) x = (frameMult x : ℂ) := by
  by_cases hx₀ : x = 0
  · subst x
    norm_num [closedCellMultiplier, frameMult]
  · have hs := (Separation.zero_or_sin_half_ne_zero (ne_two_pi_mul_of_abs_lt hx)).resolve_left hx₀
    simpa only [closedCellMultiplier_eq_solution hx₀, mul_one] using
      (corrector_entry_solutions hx₀ (1 : ℂ)).2.2.2 hs
end UnitaryProducts.PaperProof
