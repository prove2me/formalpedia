-- Prove2me | solution 2 for MatchingPolytope.Multi.eval_sum_smul_chi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:33.747312+00:00
-- url     : https://prove2.me/submissions/24844b42-c42a-4d03-bb3b-47788d0a6d10

module
public import Definitions.hex_a0.hex_09.Def_MatchingPolytope_Shrink
public import Definitions.hex_6f.hex_65.Def_MatchingPolytope_Glue
set_option autoImplicit true
@[expose] public section
public section
open MatchingPolytope MatchingPolytope.Multi
open Finset
variable {V E : Type*}
variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}
variable [DecidableEq V]
theorem solution [Fintype E] (w : Finset E → ℝ) (e : E) :
    (∑ M, w M • chi M) e = ∑ M, w M * chi M e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
