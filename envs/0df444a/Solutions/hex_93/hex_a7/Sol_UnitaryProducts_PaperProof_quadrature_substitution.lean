-- Prove2me | solution 1 for UnitaryProducts.PaperProof.quadrature_substitution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:06.548872+00:00
-- url     : https://prove2.me/submissions/b2687d98-31db-45be-bd01-6c04a435389d

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_62.hex_40.Thm_UnitaryProducts_Prose_chord_change_variable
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
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w : ℝ) :
    (∫ u : ℝ in (0 : ℝ)..1, 1 / radius w (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) / Real.sqrt (radius w (2 * u - 1)) ^ 3) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3 := by
  refine ⟨chord_change_variable (fun v ↦ 1 / radius w v), ?_⟩
  have h := chord_change_variable (fun v ↦ (1 + v) / Real.sqrt (radius w v) ^ 3)
  simpa only [show ∀ u : ℝ, 1 + (2 * u - 1) = 2 * u by intro u; ring] using h
end UnitaryProducts.PaperProof
