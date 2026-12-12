-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm14_chiral_c4_quadratic_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:21:46.925639+00:00
-- url     : https://prove2.me/submissions/76baa7ab-5477-49cc-b065-98376a883355

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < D + 6 * u ∧ 0 < D - 2 * u ∧ 0 < 2 * (u * u) ∧
    -- Discriminant numerator: (D+6u)^2*D - 128*u^2*(D-2u) > 0!
    0 < (D + 6 * u) * (D + 6 * u) * D - 128 * u * u * (D - 2 * u) ∧
    -- f(1/4) cleared by 16*D*(D-2u): D*(D-2u) - D*(D+6u) + 32*u^2 = -8*u*(D - 4*u) <= 0!
    D * (D - 2 * u) - D * (D + 6 * u) + 32 * u * u = -8 * u * (D - 4 * u) := by
  have hr : 0 ≤ D - 4 * u := by omega
  have hr2 : 0 ≤ (D - 4 * u) * (D - 4 * u) := int_sq_nonneg (D - 4 * u)
  have hru : 0 ≤ (D - 4 * u) * u := int_mul_nonneg hr (by omega)
  have hu2 : 0 < u * u := int_mul_pos hu hu
  have hu3 : 0 < (u * u) * u := int_mul_pos hu2 hu
  have hdisc : (D + 6 * u) * (D + 6 * u) * D - 128 * u * u * (D - 2 * u) =
      (D - 4 * u) * (((D - 4 * u) * (D - 4 * u)) + 24 * ((D - 4 * u) * u) + 52 * (u * u))
      + 144 * ((u * u) * u) := by grind
  have hbr : 0 ≤ ((D - 4 * u) * (D - 4 * u)) + 24 * ((D - 4 * u) * u) + 52 * (u * u) := by omega
  have hprod : 0 ≤ (D - 4 * u) * (((D - 4 * u) * (D - 4 * u)) + 24 * ((D - 4 * u) * u) + 52 * (u * u)) :=
    int_mul_nonneg hr hbr
  refine ⟨by omega, by omega, by omega, by omega, by grind⟩
