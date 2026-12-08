-- Prove2me | solution 3 for GroundTheory.ProfCoh.isDiscreteRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:05.534578+00:00
-- url     : https://prove2.me/submissions/aa459c7f-25f6-40e5-b7b8-f282bef4a34e

import Mathlib
import Definitions.hex_5f.hex_a1.Def_GroundTheory_ProfiniteCohomology_DiscreteModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe w u v
variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable [TopologicalSpace G]
theorem solution (A : Rep.{w} k G) : isDiscreteRep k G A ↔ IsDiscreteRep A := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold isDiscreteRep; try unfold IsDiscreteRep; first | rfl | simp_all | ring | omega | grind | aesop)
