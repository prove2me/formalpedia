-- Prove2me | solution 1 for UnitaryProducts.Prose.truncation_path_rowSparse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:33.370387+00:00
-- url     : https://prove2.me/submissions/65299292-ad70-4e73-8967-941ab469537e

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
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
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (H : ℝ → 𝕄) (k : ℕ)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    RowSparse (⨆ t : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H t) i j ≠ H t i j).card)
      (H s - truncHerm k (H s)) := by
  classical
  have hb (t : Icc (0 : ℝ) 1) : BddAbove (Set.range fun i : Fin d ↦
      (Finset.univ.filter fun j ↦ truncHerm k (H t) i j ≠ H t i j).card) :=
    (Set.finite_range _).bddAbove
  have hbpath : BddAbove (Set.range fun t : Icc (0 : ℝ) 1 ↦
      ⨆ i : Fin d, (Finset.univ.filter fun j ↦ truncHerm k (H t) i j ≠ H t i j).card) := by
    exact ⟨d, Set.forall_mem_range.mpr fun t ↦ ciSup_le' fun i ↦
      (Finset.card_filter_le _ _).trans (by simp)⟩
  intro i
  change (Finset.univ.filter fun j ↦ H s i j - truncHerm k (H s) i j ≠ 0).card ≤ _
  simp only [sub_ne_zero]
  simpa only [ne_comm] using
    (le_ciSup (hb ⟨s, hs⟩) i).trans (le_ciSup hbpath ⟨s, hs⟩)
end UnitaryProducts.Prose
