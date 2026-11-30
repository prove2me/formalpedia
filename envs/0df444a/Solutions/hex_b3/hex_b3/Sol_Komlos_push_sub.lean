-- Prove2me | solution 1 for Komlos.push_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:34:29.214405+00:00
-- url     : https://prove2.me/submissions/ba10d784-73b2-4b9c-adf0-6bfcf9c2cd67

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.push_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution (P Q : E →₀ ℝ) : push e he (P - Q) = push e he P - push e he Q := by
  simp only [push, embDomain_eq_mapDomain, mapDomain_sub]
end Komlos
