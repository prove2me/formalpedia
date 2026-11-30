-- Prove2me | solution 1 for Komlos.mass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:03.359864+00:00
-- url     : https://prove2.me/submissions/8b43e692-cf9a-4884-bcaf-bf1251219141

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
theorem _root_.solution {P : E →₀ ℝ} (h : ∀ x, 0 ≤ P x) : 0 ≤ mass P := by
  apply Finset.sum_nonneg
  intro x _
  exact h x
end Komlos
