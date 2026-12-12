-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.enestrom_kakeya_telescoping_deficit_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:07:14.369471+00:00
-- url     : https://prove2.me/submissions/af0d8b2e-0a4b-48b0-9b51-46e391b5283c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_83.hex_da.Thm_EigenvalueLocalizationRootGeometry_pos_pow_int
import Theorems.hex_49.hex_ca.Thm_EigenvalueLocalizationRootGeometry_pow_mono_int
import Theorems.hex_64.hex_9e.Thm_EigenvalueLocalizationRootGeometry_sum1_nonneg

open EigenvalueLocalizationRootGeometry

theorem solution (a : Nat → Int) (r : Int) (d : Nat) (hd : 1 ≤ d) :
    a d * r ^ (d + 1) - a 0 - sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = a d * (r - 1) * r ^ d + a 0 * (r ^ d - 1)
        + sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) ∧
    (1 < r → 0 < a 0 → (∀ k, k < d → a k ≤ a (k + 1)) →
      a 0 + sum1 (fun k => (a k - a (k - 1)) * r ^ k) d < a d * r ^ (d + 1)) := by
  have htel : ∀ m : Nat, sum1 (fun k => a k - a (k - 1)) m = a m - a 0 := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ t iht =>
      rw [sum1, iht]
      have hsub : t + 1 - 1 = t := by omega
      rw [hsub]; omega
  have hsplit : sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1)
      = r ^ d * sum1 (fun k => a k - a (k - 1)) (d - 1)
        - sum1 (fun k => (a k - a (k - 1)) * r ^ k) (d - 1) := by
    have hgen : ∀ m : Nat,
        sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) m
          = r ^ d * sum1 (fun k => a k - a (k - 1)) m
            - sum1 (fun k => (a k - a (k - 1)) * r ^ k) m := by
      intro m
      induction m with
      | zero => simp [sum1]
      | succ t iht => rw [sum1, sum1, sum1, iht]; grind
    exact hgen (d - 1)
  have hstep : sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = sum1 (fun k => (a k - a (k - 1)) * r ^ k) (d - 1) + (a d - a (d - 1)) * r ^ d := by
    cases d with
    | zero => omega
    | succ m => simp [sum1]
  have hid : a d * r ^ (d + 1) - a 0 - sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = a d * (r - 1) * r ^ d + a 0 * (r ^ d - 1)
        + sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) := by
    rw [hsplit, htel (d - 1), hstep]
    have hpow : r ^ (d + 1) = r ^ d * r := by grind
    rw [hpow]; grind
  refine ⟨hid, ?_⟩
  intro hr ha0 hmono
  have had_pos : 0 < a d := by
    have hge : ∀ m : Nat, m ≤ d → a 0 ≤ a m := by
      intro m hm
      induction m with
      | zero => exact Int.le_refl _
      | succ t iht =>
        have h1 := iht (by omega)
        have h2 := hmono t (by omega)
        omega
    have := hge d (Nat.le_refl d); omega
  have hrd_pos : 0 < r ^ d := pos_pow_int r (by omega) d
  have hrd_ge1 : 1 ≤ r ^ d := by
    have := pow_mono_int r hr 0 d (by omega)
    simpa using this
  have ht1 : 0 < a d * (r - 1) * r ^ d := Int.mul_pos (Int.mul_pos had_pos (by omega)) hrd_pos
  have ht2 : 0 ≤ a 0 * (r ^ d - 1) := Int.mul_nonneg (by omega) (by omega)
  have ht3 : 0 ≤ sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) :=
    sum1_nonneg (d - 1) (fun k hk1 hkd => by
      have hdiff_nn : 0 ≤ a k - a (k - 1) := by
        have hksub : (k - 1) + 1 = k := by omega
        have := hmono (k - 1) (by omega)
        rw [hksub] at this; omega
      have hpow_nn : 0 ≤ r ^ d - r ^ k := by
        have := pow_mono_int r hr k d (by omega); omega
      exact Int.mul_nonneg hdiff_nn hpow_nn)
  omega
