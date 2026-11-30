-- Prove2me | solution 1 for WeilDefect.RPB108.DNE27Odd.native_pairing_square_of_enclosures
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-11T04:32:53.75296+00:00
-- url     : https://prove2.me/submissions/6ac02a98-7a3d-41d7-bda0-b93e64a10f43

import Theorems.hex_e0.hex_78.Thm_WeilDefect_RPB108_DNE27Odd_mixed_root_certificate
import Theorems.hex_d9.hex_85.Thm_WeilDefect_RPB108_DNE27Odd_retained_energy_of_enclosures
import Theorems.hex_15.hex_5e.Thm_WeilDefect_RPB108_native_row_square_of_energy_floor
import Mathlib
import Definitions.hex_83.hex_55.Def_RPB108_DNE27Gram_Odd
import Definitions.hex_7c.hex_2a.Def_RPB108_DNE27MixedEnergy_Odd
import Definitions.hex_07.hex_96.Def_RPB108_DNE27NativePairing_Odd
import Definitions.hex_85.hex_53.Def_RPB108_ThreeGram
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108
open WeilDefect.RPB108.DNE27Odd

namespace WeilDefect.RPB108.DNE27Odd
theorem gram_scales_pos (i : Fin 3) : 0 < gramScales i := by
  fin_cases i <;> norm_num [gramScales, scales, Matrix.cons_val_two]
end WeilDefect.RPB108.DNE27Odd

namespace WeilDefect.RPB108.DNE27Odd
theorem native_dual_budget_identity :
    (∑ i : Fin 3, (nativeScaledEnvelope i)^2) = nativeDualSquare*retainedLower := by
  norm_num [nativeScaledEnvelope, nativePairingEnvelope, gramScales, scales, Matrix.cons_val_two,
    nativeDualSquare, retainedLower, Fin.sum_univ_succ]
end WeilDefect.RPB108.DNE27Odd

namespace WeilDefect.RPB108.DNE27Odd
theorem native_envelope_nonneg (i : Fin 3) : 0 ≤ nativePairingEnvelope i := by
  fin_cases i <;> norm_num [nativePairingEnvelope]
end WeilDefect.RPB108.DNE27Odd

namespace WeilDefect.RPB108.DNE27Odd
theorem native_pairing_endpoints (i : Fin 3) :
    -nativePairingEnvelope i ≤ nativePairingLower i ∧
    nativePairingUpper i ≤ nativePairingEnvelope i := by
  fin_cases i <;> norm_num [nativePairingEnvelope, nativePairingLower, nativePairingUpper]
end WeilDefect.RPB108.DNE27Odd

namespace WeilDefect.RPB108.DNE27Odd
theorem native_scaled_row_bound (a : Fin 3 → ℝ)
    (ha : ∀ i, nativePairingLower i ≤ a i ∧ a i ≤ nativePairingUpper i)
    (i : Fin 3) : ‖((gramScales i*a i : ℝ) : ℂ)‖ ≤ nativeScaledEnvelope i := by
  have hab : |a i| ≤ nativePairingEnvelope i := abs_le.mpr
    ⟨(native_pairing_endpoints i).1.trans (ha i).1,
      (ha i).2.trans (native_pairing_endpoints i).2⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (gram_scales_pos i), nativeScaledEnvelope]
  exact mul_le_mul_of_nonneg_left hab (gram_scales_pos i).le
end WeilDefect.RPB108.DNE27Odd

theorem solution (a : Fin 3 → ℝ)
    (ha : ∀ i, nativePairingLower i ≤ a i ∧ a i ≤ nativePairingUpper i)
    (V : Fin 3 → Fin 3 → ℝ)
    (hV : ∀ i j, nativeLower i j ≤ V i j ∧ V i j ≤ nativeUpper i j)
    (z : Fin 4 → ℂ) :
    ‖nativePairing a z‖^2 ≤ nativeDualSquare*complexGram V
      (fun i => (gramScales i : ℂ)*z i.succ) := by
  exact native_row_square_of_energy_floor
    (fun i => ((gramScales i*a i : ℝ) : ℂ)) (fun i => z i.succ)
    nativeScaledEnvelope retainedLower nativeDualSquare _
    (native_scaled_row_bound a ha) mixed_root_certificate.1
    native_dual_budget_identity.le (retained_energy_of_enclosures V hV z)
