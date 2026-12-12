-- Prove2me | solution 1 for SpectralSidonCore.hessenberg_d2_exact_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:06:36.12842+00:00
-- url     : https://prove2.me/submissions/bb5630ea-89e7-4b4b-8a99-da987d4f7026

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (N s1 s2 u s1' s2' u' : Int)
    (hX : N ≤ s1 - s2) (hX' : N ≤ s1' - s2')
    (hu0 : 0 ≤ u) (hu1 : 8 * u < 2 * N + 1)
    (hu0' : 0 ≤ u') (hu1' : 8 * u' < 2 * N + 1)
    (htr : s1 + s2 = s1' + s2')
    (hdet : s1 * s2 - 2 * u = s1' * s2' - 2 * u') :
    s1 = s1' ∧ s2 = s2' ∧ u = u' := by
  have hsq_id : ∀ a b : Int, (a - b) * (a - b) + 4 * (a * b) = (a + b) * (a + b) := by
    intro a b
    have hc : b * a = a * b := Int.mul_comm b a
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    rw [hc]
    omega
  have hdisc : (s1 - s2) * (s1 - s2) + 8 * u = (s1' - s2') * (s1' - s2') + 8 * u' := by
    have h1 := hsq_id s1 s2
    have h2 := hsq_id s1' s2'
    have htr2 : (s1 + s2) * (s1 + s2) = (s1' + s2') * (s1' + s2') := by rw [htr]
    omega
  have hXeq : s1 - s2 = s1' - s2' := by
    by_cases hlt : s1 - s2 < s1' - s2'
    · have hge : s1 - s2 + 1 ≤ s1' - s2' := by omega
      have hsq : (s1 - s2 + 1) * (s1 - s2 + 1) ≤ (s1' - s2') * (s1' - s2') :=
        Int.mul_le_mul hge hge (by omega) (by omega)
      have hexp : (s1 - s2 + 1) * (s1 - s2 + 1) = (s1 - s2) * (s1 - s2) + 2 * (s1 - s2) + 1 := by
        simp only [Int.add_mul, Int.mul_add]
        omega
      omega
    · by_cases hgt : s1' - s2' < s1 - s2
      · have hge : s1' - s2' + 1 ≤ s1 - s2 := by omega
        have hsq : (s1' - s2' + 1) * (s1' - s2' + 1) ≤ (s1 - s2) * (s1 - s2) :=
          Int.mul_le_mul hge hge (by omega) (by omega)
        have hexp : (s1' - s2' + 1) * (s1' - s2' + 1) = (s1' - s2') * (s1' - s2') + 2 * (s1' - s2') + 1 := by
          simp only [Int.add_mul, Int.mul_add]
          omega
        omega
      · omega
  rw [hXeq] at hdisc
  exact ⟨by omega, by omega, by omega⟩
