-- Prove2me | solution 1 for Montgomery.vload_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:56:47.53154+00:00
-- url     : https://prove2.me/submissions/404c553e-af53-4629-968b-b7375637282a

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
theorem _root_.solution (ψ φ : Finset V → ℝ) (p : V) :
    vload r G (ψ + φ) p = vload r G ψ p + vload r G φ p := by
  simp [vload, sum_add_distrib]
end Montgomery
