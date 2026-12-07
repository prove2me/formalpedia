-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.ePow_anti
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:56:33.880517+00:00
-- url     : https://prove2.me/submissions/a8228d3f-14b6-43ec-af8f-252483f1585d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution {a : ℝ} (ha : a ≤ 0) {x y : F} (hy : y ≠ 0) (hx : x ≠ 0)
    (h : modulus y ≤ modulus x) : ePow a x ≤ ePow a y := by 
  have hy_ne : modulus y ≠ 0 := fun h0 => by
    have h1 : modulus y * modulus y⁻¹ = 1 := by rw [← modulus_mul, mul_inv_cancel₀ hy, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hy_pos : (0 : ℝ) < (modulus y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy_ne)
  simp only [ePow, hx, hy, if_false]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy_pos (NNReal.coe_le_coe.mpr h) ha)
