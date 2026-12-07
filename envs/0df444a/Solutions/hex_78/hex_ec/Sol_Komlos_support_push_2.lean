-- Prove2me | solution 2 for Komlos.support_push
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:47.308814+00:00
-- url     : https://prove2.me/submissions/5ef096cd-2c75-496f-ad8e-99a4845fdc4d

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
