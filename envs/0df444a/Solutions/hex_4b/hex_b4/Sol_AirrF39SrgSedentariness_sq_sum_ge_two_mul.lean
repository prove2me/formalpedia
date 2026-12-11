-- Prove2me | solution 1 for AirrF39SrgSedentariness.sq_sum_ge_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:31:25.886711+00:00
-- url     : https://prove2.me/submissions/ce56dc4f-fed7-4ff4-903a-f2d432d5ee79

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_76.hex_3d.Thm_AirrF39SrgSedentariness_sq_add

open AirrF39SrgSedentariness

theorem solution (f g : Nat) : f * f + g * g ≥ 2 * f * g := by
  by_cases hle : f ≥ g
  · have hfg_eq : f = (f - g) + g := by omega
    have hs : f * f = (f - g) * (f - g) + 2 * (f - g) * g + g * g := by
      conv => lhs; rw [hfg_eq]
      exact sq_add (f - g) g
    have h2fg : 2 * f * g = 2 * (f - g) * g + 2 * g * g := by
      conv => lhs; rw [hfg_eq]
      simp only [Nat.mul_add, Nat.add_mul]
    have h2gg : 2 * g * g = g * g + g * g := by rw [Nat.two_mul, Nat.add_mul]
    omega
  · have hgf_eq : g = (g - f) + f := by omega
    have hs : g * g = (g - f) * (g - f) + 2 * (g - f) * f + f * f := by
      conv => lhs; rw [hgf_eq]
      exact sq_add (g - f) f
    have h2fg : 2 * f * g = 2 * (g - f) * f + 2 * f * f := by
      have hcomm : 2 * f * g = 2 * g * f := by
        rw [Nat.mul_assoc, Nat.mul_comm f g, ← Nat.mul_assoc]
      rw [hcomm]
      conv => lhs; rw [hgf_eq]
      simp only [Nat.mul_add, Nat.add_mul]
    have h2ff : 2 * f * f = f * f + f * f := by rw [Nat.two_mul, Nat.add_mul]
    omega
