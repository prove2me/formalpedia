-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_clock_primitive_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:26.877755+00:00
-- url     : https://prove2.me/submissions/19c169e0-271a-4411-89ea-2998c85bd8c9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_ce.hex_44.Thm_UnitaryProducts_PaperProof_signed_clock_error_integrable
public import Theorems.hex_a5.hex_1d.Thm_UnitaryProducts_PaperProof_rounded_clock_monotone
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (UnitStepsProse.clock u : ℝ))
      (Icc 0 T) ∧
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo (0 : ℝ) T, t ∉ E →
      HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, (UnitStepsProse.clock u : ℝ))
        (UnitStepsProse.clock t : ℝ) t := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (UnitStepsProse.clock t : ℝ)) volume 0 T := by
    have hh := (signed_clock_error_integrable 0 T).add
      (continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) (T : ℝ))
    simpa only [id_eq, sub_add_cancel] using hh
  let E := {t : ℝ | ¬ ContinuousAt (fun x : ℝ ↦ (UnitStepsProse.clock x : ℝ)) t}
  have hE : E.Countable := rounded_clock_monotone.countable_not_continuousAt
  refine ⟨(intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).mono
    Icc_subset_uIcc, E, hE, fun t ht hn ↦ ?_⟩
  have hc : ContinuousAt (fun x : ℝ ↦ (UnitStepsProse.clock x : ℝ)) t := not_not.mp hn
  exact intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))
    ⟨Ioc 0 T, Ioc_mem_nhds ht.1 ht.2, hi.1.aestronglyMeasurable⟩ hc
end UnitaryProducts.PaperProof
