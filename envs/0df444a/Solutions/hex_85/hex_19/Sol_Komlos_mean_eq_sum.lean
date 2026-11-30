-- Prove2me | solution 1 for Komlos.mean_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:14.127935+00:00
-- url     : https://prove2.me/submissions/c63158f3-b854-467a-8f84-3e504755c4da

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
theorem _root_.solution [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    mean P = ∑ x ∈ s, P x • x :=
  Finsupp.sum_of_support_subset _ h _ (by simp)
end Komlos
