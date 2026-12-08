-- Prove2me | solution 3 for Komlos.support_push
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:10.287765+00:00
-- url     : https://prove2.me/submissions/12fcaded-0e08-4913-b655-8d415b66fd33

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
theorem solution (P : E →₀ ℝ) : (push e he P).support = P.support.map ⟨e, he⟩ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold push; try unfold support; try unfold P.support.map; first | rfl | ring | abel | norm_num | simp_all | grind)
