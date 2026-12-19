-- Prove2me | solution 1 for cert246Data.certificate_from_two_row_sums
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:45:31.779301+00:00
-- url     : https://prove2.me/submissions/8ae1f0c2-5edf-4d7b-8701-ddf00c53f3ab

import Theorems.hex_e6.hex_bf.Thm_cert246Data_quadratic_forms_exact
import Theorems.hex_f5.hex_a3.Thm_cert246Data_stored_quadratic_margin
open PrimeGaps PrimeGaps.Gap246
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem solution
    (hI : (∑ row : Fin 138, certLhsStoredRow row) =
       ∑ i, ∑ j, preEpsWitnessInt.lhsPairTerm i j)
    (hJ : (∑ row : Fin 172, certRhsStoredRow row) =
       ∑ i, ∑ j, preEpsWitnessInt.rhsPairTerm i j) :
    ExistsEpsCert 50 := by
  let C := preEpsWitnessInt
  have hm := cert246Data.stored_quadratic_margin
  dsimp only at hm
  have h := hm.2.1
  rw [hI, hJ] at h
  have hq : (4 : ℚ) * ∑ i, ∑ j, (C.lhsPairTerm i j : ℚ) <
      50 * ∑ i, ∑ j, (C.rhsPairTerm i j : ℚ) := by
    exact_mod_cast h
  have eqs := cert246Data.quadratic_forms_exact
  dsimp only at eqs
  rw [eqs.1, eqs.2, mul_left_comm (4 : ℚ), mul_left_comm (50 : ℚ)] at hq
  have hd : (0 : ℚ) < epsDenom 50 25 25 := by
    unfold epsDenom
    positivity
  refine ExistsEpsCert.mk' (ε := 1 / 25) {
    N := C.N
    a := C.a
    α := fun i => C.sig (C.sigIndex i)
    coeff := fun i => C.coeff i
    cert := ?_ }
  simpa only [Nat.cast_ofNat] using lt_of_mul_lt_mul_left hq hd.le
