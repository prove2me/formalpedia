-- Prove2me | solution 1 for ZNReflectionPositivity.gram_kernel_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:22:43.564207+00:00
-- url     : https://prove2.me/submissions/339c0fee-6c1d-4a49-8612-727b4ca167d8

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_b9.hex_09.Thm_ZNReflectionPositivity_int_sq_nonneg
import Theorems.hex_29.hex_9c.Thm_ZNReflectionPositivity_sumFin_mul_left
import Theorems.hex_51.hex_34.Thm_ZNReflectionPositivity_sumFin_mul_right
import Theorems.hex_32.hex_6c.Thm_ZNReflectionPositivity_sumFin_nonneg
import Theorems.hex_82.hex_25.Thm_ZNReflectionPositivity_sumFin_swap

open ZNReflectionPositivity

theorem solution (n m : Nat) (c : Fin m → Int) (phi : Fin m → Fin n → Int)
    (hc : ∀ a, 0 ≤ c a) (F : Fin n → Int) :
    0 ≤ quadForm n (fun x y => sumFin m (fun a => c a * phi a x * phi a y)) F := by
  have h1 : ∀ x y, F x * sumFin m (fun a => c a * phi a x * phi a y) * F y =
      sumFin m (fun a => c a * ((F x * phi a x) * (F y * phi a y))) := by
    intro x y
    rw [← sumFin_mul_left, ← sumFin_mul_right]
    congr 1; funext a; grind
  have h2 : ∀ x, sumFin n (fun y => F x * sumFin m (fun a => c a * phi a x * phi a y) * F y) =
      sumFin m (fun a => sumFin n (fun y => c a * ((F x * phi a x) * (F y * phi a y)))) := by
    intro x
    have hf : (fun y => F x * sumFin m (fun a => c a * phi a x * phi a y) * F y) =
        (fun y => sumFin m (fun a => c a * ((F x * phi a x) * (F y * phi a y)))) := by
      funext y; exact h1 x y
    rw [hf, sumFin_swap]
  have h3 : ∀ a x, sumFin n (fun y => c a * ((F x * phi a x) * (F y * phi a y))) =
      c a * ((F x * phi a x) * sumFin n (fun y => F y * phi a y)) := by
    intro a x
    have hf : (fun y => c a * ((F x * phi a x) * (F y * phi a y))) =
        (fun y => (c a * (F x * phi a x)) * (F y * phi a y)) := by
      funext y; grind
    rw [hf, sumFin_mul_left]; grind
  have hrewrite :
      quadForm n (fun x y => sumFin m (fun a => c a * phi a x * phi a y)) F =
        sumFin m (fun a => c a * (sumFin n (fun x => F x * phi a x) * sumFin n (fun y => F y * phi a y))) := by
    unfold quadForm
    have hs1 : (fun x => sumFin n (fun y => F x * sumFin m (fun a => c a * phi a x * phi a y) * F y)) =
        (fun x => sumFin m (fun a => sumFin n (fun y => c a * ((F x * phi a x) * (F y * phi a y))))) := by
      funext x; exact h2 x
    rw [hs1, sumFin_swap]
    congr 1; funext a
    have hs2 : (fun x => sumFin n (fun y => c a * ((F x * phi a x) * (F y * phi a y)))) =
        (fun x => c a * ((F x * phi a x) * sumFin n (fun y => F y * phi a y))) := by
      funext x; exact h3 a x
    rw [hs2, sumFin_mul_left, sumFin_mul_right]
  rw [hrewrite]
  apply sumFin_nonneg
  intro a
  exact Int.mul_nonneg (hc a) (int_sq_nonneg (sumFin n (fun x => F x * phi a x)))
