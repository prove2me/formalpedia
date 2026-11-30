-- Prove2me | solution 1 for PI.AprimeInfW.const_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:59.583243+00:00
-- url     : https://prove2.me/submissions/864a4ab9-a142-4d42-bee8-1446389082bd

import Mathlib
import Definitions.hex_7f.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjRows
import Definitions.hex_78.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceJacHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
namespace PI.AprimeInfW
theorem _root_.solution (N P : ℝ) (k m : ℕ) (hN : N ≠ 0) (hP : P ≠ 0) :
    ((1 / P * N) ^ k)⁻¹ * (((P * N) ^ m)⁻¹ * ((1 / P ^ 2 * (N * (N ^ 2)⁻¹)) ^ m)⁻¹) = P ^ m * P ^ k / N ^ k := by
  have h1 : N * (N ^ 2)⁻¹ = N⁻¹ := by
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have h2 : 1 / P ^ 2 * N⁻¹ = (P ^ 2 * N)⁻¹ := by
    rw [one_div, mul_inv]
  rw [h1, h2, inv_pow, inv_inv, one_div, mul_pow, mul_pow, mul_pow, mul_inv, inv_pow, inv_inv, ← pow_mul]
  field_simp
  ring
end PI.AprimeInfW
