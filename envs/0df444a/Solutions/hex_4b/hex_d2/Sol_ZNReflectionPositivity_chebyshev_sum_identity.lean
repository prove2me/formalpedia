-- Prove2me | solution 1 for ZNReflectionPositivity.chebyshev_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:24:30.164668+00:00
-- url     : https://prove2.me/submissions/905cb6eb-30da-4d41-91d6-41c6c137e3d5

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_0c.hex_75.Thm_ZNReflectionPositivity_sumFin_add
import Theorems.hex_26.hex_c4.Thm_ZNReflectionPositivity_sumFin_const
import Theorems.hex_29.hex_9c.Thm_ZNReflectionPositivity_sumFin_mul_left
import Theorems.hex_51.hex_34.Thm_ZNReflectionPositivity_sumFin_mul_right
import Theorems.hex_c5.hex_f4.Thm_ZNReflectionPositivity_sumFin_sub

open ZNReflectionPositivity

theorem solution (N : Nat) (w c : Fin N → Int) :
    2 * ((N : Int) * sumFin N (fun k => w k * c k) - sumFin N w * sumFin N c) =
      sumFin N (fun j => sumFin N (fun k => (w j - w k) * (c j - c k))) := by
  have h1 : ∀ j, sumFin N (fun k => (w j - w k) * (c j - c k)) =
      (N : Int) * (w j * c j) - w j * sumFin N c - c j * sumFin N w + sumFin N (fun k => w k * c k) := by
    intro j
    have hf : (fun k => (w j - w k) * (c j - c k)) =
        (fun k => (w j * c j + w k * c k) + ((-w j) * c k + (-c j) * w k)) := by
      funext k; grind
    rw [hf, sumFin_add, sumFin_add, sumFin_add, sumFin_const, sumFin_mul_left, sumFin_mul_left]
    grind
  have hf2 : (fun j => sumFin N (fun k => (w j - w k) * (c j - c k))) =
      (fun j => ((N : Int) * (w j * c j) - w j * sumFin N c - c j * sumFin N w) + sumFin N (fun k => w k * c k)) := by
    funext j; exact h1 j
  rw [hf2, sumFin_add, sumFin_sub, sumFin_sub, sumFin_const, sumFin_mul_left, sumFin_mul_right, sumFin_mul_right]
  grind
