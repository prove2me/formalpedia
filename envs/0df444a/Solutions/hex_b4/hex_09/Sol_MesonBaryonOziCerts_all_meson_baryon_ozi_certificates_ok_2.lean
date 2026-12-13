-- Prove2me | solution 2 for MesonBaryonOziCerts.all_meson_baryon_ozi_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.479628+00:00
-- url     : https://prove2.me/submissions/3a0479a7-0be6-44bc-afaf-7ed6c5653dfa

import Mathlib
import Definitions.hex_3e.hex_d3.Def_MesonBaryonOziCerts_83795P

open MesonBaryonOziCerts
theorem solution :
    check_hadron_mass_floors = true ∧
    check_1d_correlators = true ∧
    check_4d_ozi_mixing = true ∧
    check_ozi_identities = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
