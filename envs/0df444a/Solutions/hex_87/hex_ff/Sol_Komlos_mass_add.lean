-- Prove2me | solution 1 for Komlos.mass_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:28:02.709341+00:00
-- url     : https://prove2.me/submissions/6d504140-982c-4fb4-82da-71b4d0cf2b00

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution (P Q : E →₀ ℝ) : mass (P + Q) = mass P + mass Q :=
  Finsupp.sum_add_index' (by simp) (by simp)
end Komlos
