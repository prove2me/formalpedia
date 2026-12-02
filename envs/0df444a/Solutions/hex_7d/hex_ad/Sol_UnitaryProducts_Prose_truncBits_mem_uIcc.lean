-- Prove2me | solution 1 for UnitaryProducts.Prose.truncBits_mem_uIcc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:36.028016+00:00
-- url     : https://prove2.me/submissions/fc4ad5ff-e409-40b9-af20-b8bc35502c26

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_3c.hex_05.Thm_UnitaryProducts_Prose_truncBits_nonneg_le
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution (k : ℕ) (x : ℝ) : truncBits k x ∈ uIcc 0 x := by
  rw [mem_uIcc]
  rcases le_total 0 x with hx | hx
  · exact Or.inl (truncBits_nonneg_le k hx)
  · obtain ⟨h0, hle⟩ := truncBits_nonneg_le k (neg_nonneg.mpr hx)
    rw [truncBits_neg] at h0 hle
    exact Or.inr ⟨by linarith, by linarith⟩
end UnitaryProducts.Prose
