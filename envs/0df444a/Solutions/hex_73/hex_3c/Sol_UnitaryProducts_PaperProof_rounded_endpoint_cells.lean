-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_endpoint_cells
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:26.548421+00:00
-- url     : https://prove2.me/submissions/cca191f8-49cd-4b98-85d3-9b408bfffa52

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Theorems.hex_71.hex_b1.Thm_UnitaryProducts_PaperProof_rounded_cell_iff
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Set Real
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℕ} (hT : 1 ≤ T) :
    clock ⁻¹' {(0 : ℤ)} ∩ Icc (0 : ℝ) T = Ico 0 (1 / 2) ∧
    clock ⁻¹' {(T : ℤ)} ∩ Icc (0 : ℝ) T = Icc ((T : ℝ) - 1 / 2) T := by
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  constructor
  · ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, rounded_cell_iff,
      Int.cast_zero, sub_zero, mem_Icc, mem_Ico]
    constructor
    · intro h
      exact ⟨h.2.1, h.1.2⟩
    · intro h
      exact ⟨⟨by linarith [h.1], h.2⟩, ⟨h.1, by linarith [h.2]⟩⟩
  · ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, rounded_cell_iff,
      Int.cast_natCast, mem_Icc]
    constructor
    · intro h
      exact ⟨by linarith [h.1.1], h.2.2⟩
    · intro h
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩,
        ⟨by linarith [h.1], h.2⟩⟩
end UnitaryProducts.PaperProof
