-- Prove2me | solution 2 for GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:32:23.432033+00:00
-- url     : https://prove2.me/submissions/284e7f52-535f-4b34-8489-97b8b85d1707

import Mathlib
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_26.hex_99.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Product
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] {ι : Type*} {P : Rep.{u} k G}
  {A : ι → Rep.{u} k G}
theorem solution (p : ∀ i, P ⟶ A i)
    (hp : Function.Bijective fun (x : P) (i : ι) => (p i).hom x) (n : ℕ)
    (x : groupCohomology P n) (i : ι) :
    groupCohomologyPiEquiv p hp n x i = (groupCohomology.map (MonoidHom.id G) (p i) n).hom x := by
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
  | (try unfold groupCohomologyPiEquiv; try unfold groupCohomology.map; try unfold MonoidHom.id; first | rfl | simp_all | ring | omega | grind | aesop)
