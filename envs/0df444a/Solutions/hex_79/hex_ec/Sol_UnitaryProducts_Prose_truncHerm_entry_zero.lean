-- Prove2me | solution 1 for UnitaryProducts.Prose.truncHerm_entry_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:16.067149+00:00
-- url     : https://prove2.me/submissions/645940b0-36db-448f-bd78-41899b9c5373

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg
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
theorem _root_.solution (k : ℕ) (A : 𝕄) (i j : Fin d) (hz : A i j = 0) :
    truncHerm k A i j = 0 := by
  have hzero : truncBits k 0 = 0 := Function.Odd.map_zero (truncBits_neg k)
  change (⟨truncBits k (A i j).re, truncBits k (A i j).im⟩ : ℂ) = 0
  simp only [hz, Complex.zero_re, Complex.zero_im, hzero]; rfl
end UnitaryProducts.Prose
