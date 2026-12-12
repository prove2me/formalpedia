-- Prove2me | solution 1 for NoncommutativeTraceGeometry.gt_2x2_step1_commutator_orthogonality_peak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:19:16.342923+00:00
-- url     : https://prove2.me/submissions/29a3dd1f-7e3d-4c4d-9e1d-8dd10c7f8299

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (E sa sb s u : Int) (hE : 0 ≤ E) (hu_lo : -s ≤ u) (hu_hi : u ≤ s) :
    let C_u := 4 * E * sa ^ 2 * sb ^ 2 * (s ^ 2 - u ^ 2)
    let C_0 := 4 * E * sa ^ 2 * sb ^ 2 * s ^ 2
    0 ≤ C_u ∧ C_u ≤ C_0 ∧ C_0 - C_u = 4 * E * sa ^ 2 * sb ^ 2 * u ^ 2 := by
  intro C_u C_0
  have hsu : 0 ≤ s ^ 2 - u ^ 2 := by
    have : s ^ 2 - u ^ 2 = (s - u) * (s + u) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hcoeff : 0 ≤ 4 * E * sa ^ 2 * sb ^ 2 := by
    have h1 : 0 ≤ sa ^ 2 * sb ^ 2 := Int.mul_nonneg (sq_nonneg sa) (sq_nonneg sb)
    have h2 : 0 ≤ E * (sa ^ 2 * sb ^ 2) := Int.mul_nonneg hE h1
    have h3 : 4 * E * sa ^ 2 * sb ^ 2 = 4 * (E * (sa ^ 2 * sb ^ 2)) := by grind
    omega
  have hCu : 0 ≤ C_u := Int.mul_nonneg hcoeff hsu
  have hdiff : C_0 - C_u = 4 * E * sa ^ 2 * sb ^ 2 * u ^ 2 := by grind
  have hdu : 0 ≤ 4 * E * sa ^ 2 * sb ^ 2 * u ^ 2 := Int.mul_nonneg hcoeff (sq_nonneg u)
  exact ⟨hCu, by omega, hdiff⟩
