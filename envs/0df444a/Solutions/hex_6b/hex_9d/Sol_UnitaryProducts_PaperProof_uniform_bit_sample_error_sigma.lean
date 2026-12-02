-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_bit_sample_error_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:25.463162+00:00
-- url     : https://prove2.me/submissions/bdaed0aa-49ba-4a64-9567-2d2103087cde

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_90.hex_87.Thm_UnitaryProducts_PaperProof_uniform_bit_sample_error
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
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
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} {N : ℕ}
    (hH : IsTimeDepHamiltonian H) (k : ℕ) :
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    (⨆ j : Fin (N + 1),
      ‖H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N))‖) ≤
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ := by
  classical
  intro σ
  have hb (s : Icc (0 : ℝ) 1) : BddAbove (Set.range fun i : Fin d ↦
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) :=
    (Set.finite_range _).bddAbove
  have hbpath : BddAbove (Set.range fun s : Icc (0 : ℝ) 1 ↦
      ⨆ i : Fin d, (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) := by
    exact ⟨d, Set.forall_mem_range.mpr fun s ↦ ciSup_le' fun i ↦
      (Finset.card_filter_le _ _).trans (by simp)⟩
  apply uniform_bit_sample_error hH k σ
  intro j i
  let s : Icc (0 : ℝ) 1 := ⟨(j : ℝ) / N, walkCubic_sample (by omega)⟩
  change (Finset.univ.filter fun l ↦ H s i l - truncHerm k (H s) i l ≠ 0).card ≤ σ
  simp only [sub_ne_zero]
  simpa only [σ, ne_comm] using (le_ciSup (hb s) i).trans (le_ciSup hbpath s)
end UnitaryProducts.PaperProof
