-- Prove2me | solution 2 for FractionalColouring.sum_filter_ite_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:57:05.854807+00:00
-- url     : https://prove2.me/submissions/4fad6a0c-bdb6-4599-ad74-965815838788

module
public import Definitions.hex_c0.hex_40.Def_FractionalLib_Basic
public import Definitions.hex_54.hex_ec.Def_Mycielski_Basic
public import Definitions.hex_8d.hex_41.Def_FractionalLib_LarsenProppUllman
set_option autoImplicit true
@[expose] public section
public section
open Finset hiding shadow
open Mycielski
open FractionalColouring
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {G}
theorem solution (u : Vertex V) (L : Finset (Vertex V)) (c : ℝ) :
    ∑ S ∈ univ.filter (fun S => u ∈ S), (if S = L then c else 0) = if u ∈ L then c else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
