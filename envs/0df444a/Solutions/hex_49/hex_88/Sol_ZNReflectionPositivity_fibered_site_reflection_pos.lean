-- Prove2me | solution 1 for ZNReflectionPositivity.fibered_site_reflection_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:23:00.332947+00:00
-- url     : https://prove2.me/submissions/6bb58151-ec9d-4855-8d3e-b41f34927aa8

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_88.hex_13.Thm_ZNReflectionPositivity_gram_kernel_psd
import Theorems.hex_32.hex_6c.Thm_ZNReflectionPositivity_sumFin_nonneg

open ZNReflectionPositivity

theorem solution (n0 np : Nat)
    (w0 : Fin n0 → Int) (wp : Fin np → Fin n0 → Int) (F : Fin np → Fin n0 → Int)
    (hw0 : ∀ u0, 0 ≤ w0 u0) :
    0 ≤ sumFin n0 (fun u0 =>
          w0 u0 * quadForm np (fun x y => wp x u0 * wp y u0) (fun x => F x u0)) := by
  apply sumFin_nonneg
  intro u0
  have hq : 0 ≤ quadForm np (fun x y => wp x u0 * wp y u0) (fun x => F x u0) := by
    have hgram := gram_kernel_psd np 1 (fun _ => 1) (fun _ x => wp x u0)
      (fun _ => by omega) (fun x => F x u0)
    have heq : (fun x y => sumFin 1 (fun a => (1 : Int) * wp x u0 * wp y u0)) =
        (fun x y => wp x u0 * wp y u0) := by
      funext x y; simp [sumFin]
    rw [heq] at hgram
    exact hgram
  exact Int.mul_nonneg (hw0 u0) hq
