-- Prove2me | solution 1 for YM227.adjoint_eta_and_loewner_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:26:00.076607+00:00
-- url     : https://prove2.me/submissions/f4981f59-6640-492c-9666-d036ba9fd8c2

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_a0.hex_ef.Thm_YM227_add_mul_z
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
import Theorems.hex_74.hex_a3.Thm_YM227_mul_comm_z
import Theorems.hex_a0.hex_62.Thm_YM227_mul_le_mul_left_z
import Theorems.hex_71.hex_f5.Thm_YM227_sub_add_cancel_z
import Theorems.hex_58.hex_c6.Thm_YM227_sub_le_z

open YM227

theorem solution (e M s : Nat) (hs : s <= M) :
    e * e * (4 * M * M - e * e) <= 4 * M * M * (e * e) ∧
    (M - s) * (M + s) + s * s = M * M := by
  constructor
  · have hsub : 4 * M * M - e * e <= 4 * M * M := sub_le_z (4 * M * M) (e * e)
    have hm : e * e * (4 * M * M - e * e) <= e * e * (4 * M * M) := mul_le_mul_left_z (e * e) hsub
    rw [mul_comm_z (e * e) (4 * M * M)] at hm
    exact hm
  · have hms : (M - s) + s = M := sub_add_cancel_z hs
    have h1 : (M - s) * (M + s) + s * s = (M - s) * M + ((M - s) * s + s * s) := by
      rw [mul_add_z, add_assoc_z]
    have h2 : (M - s) * s + s * s = M * s := by
      rw [← add_mul_z, hms]
    have h3 : (M - s) * M + M * s = M * M := by
      rw [mul_comm_z M s, ← add_mul_z, hms]
    rw [h1, h2, h3]
