-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.lemma21_first_order_threshold_2_minus_inv_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:24:27.848248+00:00
-- url     : https://prove2.me/submissions/8ecce713-529d-48fe-8e4e-3452f45e14a4

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (k pn pd : Int) :
    pn * (k - 1) - (pn - pd) * (2 * k - 1) = (2 * k - 1) * pd - k * pn := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have a1 : pn * (2 * k) = 2 * (k * pn) := by ac_rfl
  have a2 : pn * k = k * pn := by ac_rfl
  have a3 : pd * (2 * k) = 2 * k * pd := by ac_rfl
  rw [a1, a2, a3]; omega
