-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_tateCompactCohomologyRes_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:41:50.726887+00:00
-- url     : https://prove2.me/submissions/f9cffc07-2041-4e9a-9e24-1b2dc3b4a9fb

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
import Theorems.hex_df.hex_23.Thm_GroundTheory_ProfCoh_eq_zero_tateCompactCohomologyRes_of_retract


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
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
omit [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {k : Type u} [CommRing k]
    {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [Subsingleton A] (n : ℕ)
    (hB : ∀ x : tateCompactCohomologyRes φ ψ B n, x = 0) (x : tateCompactCohomologyRes φ ψ A n) :
    x = 0 :=
  eq_zero_tateCompactCohomologyRes_of_retract φ ψ (0 : A ⟶ B) 0
    (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))
    n hB x
end GroundTheory.ProfCoh
