-- Prove2me | solution 2 for GroundTheory.ProfCoh.dualityMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:34:54.557214+00:00
-- url     : https://prove2.me/submissions/eaf5bcd0-c771-457c-8480-b55d97568e3b

import Mathlib
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m)
    (t : cohomology D m →+ ZMod n) (M : Rep.{u} k G) [IsDiscreteRep M]
    [IsDiscreteRep (dualRep D M)] (x : cohomology M r) (y : cohomology (dualRep D M) s) :
    dualityMap D h t M x y = t (cupPairing (evalPairing D M) h x y) := by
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
  | (try unfold dualityMap; try unfold cupPairing; try unfold evalPairing; first | rfl | simp_all | ring | omega | grind | aesop)
