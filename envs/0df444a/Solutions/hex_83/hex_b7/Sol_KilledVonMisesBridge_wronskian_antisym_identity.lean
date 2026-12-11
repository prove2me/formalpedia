-- Prove2me | solution 1 for KilledVonMisesBridge.wronskian_antisym_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:07:28.413162+00:00
-- url     : https://prove2.me/submissions/5445d095-09f4-4173-a023-5780799556c3

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S
import Theorems.hex_c3.hex_a9.Thm_KilledVonMisesBridge_finSum_add
import Theorems.hex_71.hex_31.Thm_KilledVonMisesBridge_finSum_const_mul
import Theorems.hex_b4.hex_8a.Thm_KilledVonMisesBridge_finSum_swap

open KilledVonMisesBridge

theorem solution (N : Nat) (a b : Nat → Rat) (G : Nat → Nat → Rat)
    (hanti : ∀ m n, G n m = -G m n) :
    2 * finSum N (fun m => finSum N (fun n => a m * b n * G m n)) =
    finSum N (fun m => finSum N (fun n => (a m * b n - a n * b m) * G m n)) := by
  have hswap :
      finSum N (fun m => finSum N (fun n => a n * b m * G m n)) =
      -finSum N (fun m => finSum N (fun n => a m * b n * G m n)) := by
    rw [finSum_swap]
    have hstep : ∀ m, finSum N (fun n => a m * b n * G n m) =
        (-1 : Rat) * finSum N (fun n => a m * b n * G m n) := by
      intro m
      rw [← finSum_const_mul]
      congr 1; funext n; rw [hanti m n]; grind
    have hall : finSum N (fun m => finSum N (fun n => a m * b n * G n m)) =
        (-1 : Rat) * finSum N (fun m => finSum N (fun n => a m * b n * G m n)) := by
      rw [← finSum_const_mul]
      congr 1; funext m; exact hstep m
    rw [hall]; grind
  have hdiff :
      finSum N (fun m => finSum N (fun n => (a m * b n - a n * b m) * G m n)) =
      finSum N (fun m => finSum N (fun n => a m * b n * G m n)) +
      finSum N (fun m => finSum N (fun n => -(a n * b m * G m n))) := by
    rw [← finSum_add]
    congr 1; funext m
    rw [← finSum_add]
    congr 1; funext n
    grind
  have hneg2 :
      finSum N (fun m => finSum N (fun n => -(a n * b m * G m n))) =
      -finSum N (fun m => finSum N (fun n => a n * b m * G m n)) := by
    have h1 : ∀ m, finSum N (fun n => -(a n * b m * G m n)) =
        (-1 : Rat) * finSum N (fun n => a n * b m * G m n) := by
      intro m; rw [← finSum_const_mul]; congr 1; funext n; grind
    have h2 : finSum N (fun m => finSum N (fun n => -(a n * b m * G m n))) =
        (-1 : Rat) * finSum N (fun m => finSum N (fun n => a n * b m * G m n)) := by
      rw [← finSum_const_mul]; congr 1; funext m; exact h1 m
    rw [h2]; grind
  rw [hdiff, hneg2, hswap]
  grind
