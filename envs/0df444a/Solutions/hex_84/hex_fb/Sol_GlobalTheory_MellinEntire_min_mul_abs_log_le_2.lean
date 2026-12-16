-- Prove2me | solution 2 for GlobalTheory.MellinEntire.min_mul_abs_log_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:27:38.885385+00:00
-- url     : https://prove2.me/submissions/30bde5a5-90d0-4ae3-9aad-5cf8a0b888c5

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.MellinEntire
theorem _root_.solution {t : ℝ} (ht : 0 < t) : min t t⁻¹ * |Real.log t| ≤ 1 := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left (h.trans ((one_le_inv₀ ht).mpr h)), abs_of_nonpos (Real.log_nonpos ht.le h)]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at this
    have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    nlinarith [mul_le_mul_of_nonneg_left this ht.le]
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h), abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos ht
    have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
    have h3 : 0 < t⁻¹ := inv_pos.mpr ht
    nlinarith [mul_le_mul_of_nonneg_left this h3.le]
