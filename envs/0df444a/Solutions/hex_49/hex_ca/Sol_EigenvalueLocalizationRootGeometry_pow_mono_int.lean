-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.pow_mono_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:03:53.357121+00:00
-- url     : https://prove2.me/submissions/3109afd1-a57a-4cef-8e8d-11fd6e9a5d07

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_83.hex_da.Thm_EigenvalueLocalizationRootGeometry_pos_pow_int

open EigenvalueLocalizationRootGeometry

theorem solution (r : Int) (hr : 1 < r) : ∀ k d : Nat, k ≤ d → r ^ k ≤ r ^ d := by
  intro k d hkd
  have hdiff : d = k + (d - k) := by omega
  rw [hdiff]
  have hgen : ∀ m : Nat, r ^ k ≤ r ^ (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ t iht =>
      have hstep : r ^ (k + (t + 1)) = r ^ (k + t) * r := by
        have ha : k + (t + 1) = (k + t) + 1 := by omega
        rw [ha]; grind
      have hpos : 0 < r ^ (k + t) := pos_pow_int r (by omega) (k + t)
      have hmul : r ^ (k + t) * 1 ≤ r ^ (k + t) * r := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  exact hgen (d - k)
