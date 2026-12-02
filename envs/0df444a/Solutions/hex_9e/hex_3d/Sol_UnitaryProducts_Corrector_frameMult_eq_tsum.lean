-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameMult_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:22.743187+00:00
-- url     : https://prove2.me/submissions/f9a9b9e5-1d5c-4d57-a039-df8dbb72e9c5

module
public import Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Theorems.hex_1b.hex_ca.Thm_UnitaryProducts_Corrector_cot_form_eq_partialFractions
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : ∀ n : ℤ, x ≠ 2*π*n) :
    frameMult x = ∑' n : ℕ+, 2/(4*π^2*(n : ℝ)^2-x^2) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  rw [frameMult, if_neg hx0]
  exact cot_form_eq_partialFractions hx
end UnitaryProducts.Corrector
