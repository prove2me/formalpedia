-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.fujiwara_binary_telescoping_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:08:04.423857+00:00
-- url     : https://prove2.me/submissions/dcb22568-ff89-4ad8-8640-2dfb9669c5fc

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr
import Theorems.hex_a5.hex_c8.Thm_EigenvalueLocalizationRootGeometry_sum1_mul_left

open EigenvalueLocalizationRootGeometry

theorem solution :
    ∀ d : Nat, 1 ≤ d → sum1 (fun k => (2 : Int) ^ (d - k)) (d - 1) + 2 = (2 : Int) ^ d
  | 0, h => by omega
  | 1, _ => by simp [sum1]
  | r + 2, _ => by
    have ih := solution (r + 1) (by omega)
    have hshift : sum1 (fun k => (2 : Int) ^ (r + 2 - k)) (r + 1)
        = 2 * sum1 (fun k => (2 : Int) ^ (r + 1 - k)) r + 2 := by
      rw [sum1]
      have hlast : (2 : Int) ^ (r + 2 - (r + 1)) = 2 := by
        have : r + 2 - (r + 1) = 1 := by omega
        rw [this]; simp
      have hscale : sum1 (fun k => (2 : Int) ^ (r + 2 - k)) r
          = 2 * sum1 (fun k => (2 : Int) ^ (r + 1 - k)) r := by
        rw [sum1_mul_left]
        exact sum1_congr r (fun k hk1 hkr => by
          have hexp : r + 2 - k = (r + 1 - k) + 1 := by omega
          rw [hexp]; grind)
      rw [hscale, hlast]
    have hsub1 : r + 2 - 1 = r + 1 := by omega
    have hsub2 : r + 1 - 1 = r := by omega
    rw [hsub1, hshift]
    rw [hsub2] at ih
    have hpow : (2 : Int) ^ (r + 2) = 2 * (2 : Int) ^ (r + 1) := by grind
    rw [hpow]; omega
