-- Prove2me | solution 1 for DephasingAugmentedBsm.thm02_sherman_morrison_healing_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:04:17.397142+00:00
-- url     : https://prove2.me/submissions/5b3fe9f8-b2d2-4d58-9487-a0fd71fdc1ae

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution
    (Ns Ds phi1 phi2 : Int) (hNs : 0 < Ns) (hDs : 0 < Ds) (hphi1 : 0 ≤ phi1) (h12 : phi1 ≤ phi2) :
    0 < Ds + phi1 * Ns ∧ 0 < Ds + phi2 * Ns ∧
    Ns * (Ds + phi1 * Ns) ≤ Ns * (Ds + phi2 * Ns) := by
  have h1 : 0 ≤ phi1 * Ns := int_mul_nonneg hphi1 (by omega)
  have h2 : 0 ≤ phi2 * Ns := int_mul_nonneg (by omega) (by omega)
  have hd : 0 ≤ (phi2 - phi1) * Ns := int_mul_nonneg (by omega) (by omega)
  have hmul : 0 ≤ Ns * ((phi2 - phi1) * Ns) := int_mul_nonneg (by omega) hd
  refine ⟨by omega, by omega, ?_⟩
  have hrew : Ns * (Ds + phi2 * Ns) - Ns * (Ds + phi1 * Ns) = Ns * ((phi2 - phi1) * Ns) := by grind
  omega
