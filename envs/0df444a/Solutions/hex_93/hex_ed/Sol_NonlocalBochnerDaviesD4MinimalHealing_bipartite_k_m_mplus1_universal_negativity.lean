-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.bipartite_k_m_mplus1_universal_negativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:05:16.446851+00:00
-- url     : https://prove2.me/submissions/50290852-50b5-4740-bf33-8283af6659b8

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (m : Int) (hm : m ≥ 2) :
    let n := m + 1
    let D := m * m + n * n
    let num := (m - n) * D + 4 * n
    D = 2 * m * m + 2 * m + 1 ∧
    num = -2 * m * m + 2 * m + 3 ∧
    D > 0 ∧
    num < 0 := by
  have hm2 : m * (m - 1) ≥ 2 := by
    have h1 : 0 ≤ (m - 2) * (m + 1) := mul_nonneg_int (by omega) (by omega)
    have heq : m * (m - 1) - 2 = (m - 2) * (m + 1) := by grind
    omega
  have hm2_pos : m * m ≥ 4 := by
    have h1 : 0 ≤ (m - 2) * (m + 2) := mul_nonneg_int (by omega) (by omega)
    have heq : m * m - 4 = (m - 2) * (m + 2) := by grind
    omega
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have heq : m * m + (m + 1) * (m + 1) = 2 * (m * m) + 2 * m + 1 := by grind
    omega
  · have heq : (m - (m + 1)) * (m * m + (m + 1) * (m + 1)) + 4 * (m + 1)
             = -2 * (m * (m - 1)) + 3 := by grind
    omega
