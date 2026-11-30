-- Prove2me | solution 1 for Nikodym.Scaffold.box_sub
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:48:30.773058+00:00
-- url     : https://prove2.me/submissions/c3931cb7-643b-4f01-9d19-91394be10605

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem solution {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x - y ∈ box σ (S + T) := by
  intro i
  rw [map_sub]
  exact (abs_sub _ _).trans (add_le_add (hx i) (hy i))
