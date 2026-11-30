-- Prove2me | solution 1 for Montgomery.total_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:48.938741+00:00
-- url     : https://prove2.me/submissions/c363d55c-90c5-4961-b8c7-e7ec31ec4e48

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
theorem _root_.solution (c : ℝ) (ψ : Finset V → ℝ) :
    total r G (c • ψ) = c * total r G ψ := by
  simp [total, mul_sum]
end Montgomery
