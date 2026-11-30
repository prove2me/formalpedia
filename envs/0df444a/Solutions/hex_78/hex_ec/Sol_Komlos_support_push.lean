-- Prove2me | solution 1 for Komlos.support_push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:34:02.079523+00:00
-- url     : https://prove2.me/submissions/8b2f86f0-75e7-4cbe-bb00-969ce2192fe7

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
namespace Komlos
theorem _root_.solution (P : E →₀ ℝ) : (push e he P).support = P.support.map ⟨e, he⟩ :=
  Finsupp.support_embDomain _ _
end Komlos
