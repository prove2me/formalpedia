-- Prove2me | solution 3 for GroundTheory.GroupCoh.mem_normRangeInvariants_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:29.885529+00:00
-- url     : https://prove2.me/submissions/d9da3426-0508-4c1d-8894-c1817aa4678c

import Mathlib
import Definitions.hex_61.hex_c2.Def_GroundTheory_TateCohomology_ModuleHomologyData
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Representation groupCohomology groupHomology
universe u
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
theorem solution (M : Rep.{u} R G) (x : M.ρ.invariants) :
    x ∈ normRangeInvariants M ↔ ∃ m, M.ρ.norm m = x := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold normRangeInvariants; try unfold norm; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
