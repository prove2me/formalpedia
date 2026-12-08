-- Prove2me | solution 2 for GroundTheory.ProfCoh.shapiroMap_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:26.441286+00:00
-- url     : https://prove2.me/submissions/5636b66d-b928-4628-9d75-a733353388bb

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) {A B : Rep.{u} k G} [IsDiscreteRep A]
  [IsDiscreteRep B] {p q n : ℕ}
theorem solution {C : Rep.{u} k (U : Subgroup G)} [IsDiscreteRep C] (m : ℕ)
    (w : cohomology C m) : shapiroMap U C m (inv (shapiroMap U C m) w) = w := by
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
  | (try unfold shapiroMap; try unfold inv; first | rfl | simp_all | ring | omega | grind | aesop)
