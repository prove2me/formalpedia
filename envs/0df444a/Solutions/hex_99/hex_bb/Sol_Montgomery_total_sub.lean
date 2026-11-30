-- Prove2me | solution 1 for Montgomery.total_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:20:24.799324+00:00
-- url     : https://prove2.me/submissions/df8171c7-a2c5-468b-9ca0-3665a56810d5

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (ψ φ : Finset V → ℝ) :
    total r G (ψ - φ) = total r G ψ - total r G φ := by
  simp [total, sum_sub_distrib]
end Montgomery
