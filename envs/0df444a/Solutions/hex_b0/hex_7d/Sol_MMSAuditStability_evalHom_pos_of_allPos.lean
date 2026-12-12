-- Prove2me | solution 1 for MMSAuditStability.evalHom_pos_of_allPos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:26:02.434712+00:00
-- url     : https://prove2.me/submissions/a9561846-691e-4d97-aaf0-38540ef08c29

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_e0.hex_9d.Thm_MMSAuditStability_int_pow_nonneg
import Theorems.hex_41.hex_17.Thm_MMSAuditStability_int_pow_pos

open MMSAuditStability

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (p : List Int) (hne : p ≠ []) (hall : allPos p = true) :
    0 < evalHom x y p := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    unfold allPos at hall
    have ha_b : decide (0 < a) = true := by
      cases h1 : decide (0 < a)
      · rw [h1] at hall; cases hall
      · rfl
    have has_b : allPos as = true := by rw [ha_b] at hall; exact hall
    have ha : 0 < a := of_decide_eq_true ha_b
    change 0 < a * (y ^ as.length) + x * evalHom x y as
    cases as with
    | nil =>
      simp only [List.length_nil, Int.pow_zero, evalHom]
      rw [Int.mul_one, Int.mul_zero]; omega
    | cons b bs =>
      have hsub : 0 < evalHom x y (b :: bs) := ih (fun h => by cases h) has_b
      have hterm1 : 0 ≤ a * (y ^ (b :: bs).length) :=
        Int.mul_nonneg (by omega) (int_pow_nonneg y hy _)
      have hterm2 : 0 ≤ x * evalHom x y (b :: bs) :=
        Int.mul_nonneg hx (by omega)
      cases hx0 : decide (0 < x) with
      | true =>
        have hx_pos : 0 < x := of_decide_eq_true hx0
        have h2p : 0 < x * evalHom x y (b :: bs) := Int.mul_pos hx_pos hsub
        omega
      | false =>
        have hy_pos : 0 < y := by
          have : ¬ (0 < x) := of_decide_eq_false hx0
          omega
        have h1p : 0 < a * (y ^ (b :: bs).length) := Int.mul_pos ha (int_pow_pos y hy_pos _)
        omega
