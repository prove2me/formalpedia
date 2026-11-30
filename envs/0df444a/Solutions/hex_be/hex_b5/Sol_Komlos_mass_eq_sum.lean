-- Prove2me | solution 1 for Komlos.mass_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:31:45.209319+00:00
-- url     : https://prove2.me/submissions/98cc750f-871d-4f61-97f1-b60533ecdd83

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
theorem _root_.solution {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    mass P = ∑ x ∈ s, P x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)
end Komlos
