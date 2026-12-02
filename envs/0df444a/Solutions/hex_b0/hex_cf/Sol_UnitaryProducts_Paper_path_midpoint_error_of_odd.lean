-- Prove2me | solution 1 for UnitaryProducts.Paper.path_midpoint_error_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:50.012971+00:00
-- url     : https://prove2.me/submissions/0e1f9f08-fc2a-45d1-a2c8-1f4fcd3f4f3a

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_a0.hex_59.Thm_UnitaryProducts_Paper_midpoint_error_of_odd
public import Theorems.hex_33.hex_5e.Thm_UnitaryProducts_Paper_checkpoints_rescale
public import Theorems.hex_d0.hex_d5.Thm_UnitaryProducts_Paper_midpointProductOver_rescale
public import Theorems.hex_97.hex_31.Thm_UnitaryProducts_Paper_osc_rescale
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x)
    (n : ℕ) (s : ℕ → ℝ) (hs : (variationCheckpoints H 1 n).2.1 s) :
    ‖midpointProductOver ((levelFunctionData F).2 H) T n s - U T‖ ≤
      T * ((∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1),
        ‖H x - H ((s j + s (j + 1)) / 2)‖) +
      ⨆ j : Fin n, ‖H ((s j + s (j + 1)) / 2) -
        (levelFunctionData F).1 (H ((s j + s (j + 1)) / 2))‖) := by
  have hb := midpoint_error_of_odd hT (regulated_rescale hT hreg)
    (fun t ht ↦ hH (t / T) ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩)
    hU F hodd n (fun j ↦ T * s j) (checkpoints_rescale hT hs _)
  have hW : midpointProduct ((levelFunctionData F).2 (fun t ↦ H (t / T))) n
      (fun j ↦ T * s j) = midpointProductOver ((levelFunctionData F).2 H) T n s :=
    midpointProductOver_rescale ((levelFunctionData F).2 H) hT.ne' n s
  have hm : ∀ j, (T * s j + T * s (j + 1)) / 2 / T = (s j + s (j + 1)) / 2 :=
    fun j ↦ by field_simp
  rw [hW, osc_rescale H hT n s] at hb
  simp only [hm] at hb
  rwa [mul_add]
end UnitaryProducts.Paper
