-- Prove2me | solution 1 for UnitaryProducts.Prose.truncation_changed_count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:16.284921+00:00
-- url     : https://prove2.me/submissions/17723b1e-3ede-40a1-8932-151436caa95a

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_79.hex_ec.Thm_UnitaryProducts_Prose_truncHerm_entry_zero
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
theorem _root_.solution (k : ℕ) (A : 𝕄) (i : Fin d) :
    (Finset.univ.filter fun j ↦ truncHerm k A i j ≠ A i j).card ≤
      (Finset.univ.filter fun j ↦ A i j ≠ 0).card := by
  classical
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun hz ↦ hj ((truncHerm_entry_zero k A i j hz).trans hz.symm)
end UnitaryProducts.Prose
