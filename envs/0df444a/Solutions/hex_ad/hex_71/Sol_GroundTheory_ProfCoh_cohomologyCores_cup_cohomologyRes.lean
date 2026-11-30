-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCores_cup_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:39:22.592917+00:00
-- url     : https://prove2.me/submissions/8b06915e-a180-4362-bb09-2e257a435c28

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Theorems.hex_e2.hex_b2.Thm_GroundTheory_ProfCoh_coindTensorRight_comp_coindEvalOne
import Theorems.hex_ec.hex_3a.Thm_GroundTheory_ProfCoh_coindTensorRight_comp_coindTrace
import Theorems.hex_de.hex_5d.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_cohomologyMap
import Theorems.hex_7e.hex_dd.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyMapAlong
import Theorems.hex_5e.hex_32.Thm_GroundTheory_ProfCoh_shapiroMap_inv_apply
import Theorems.hex_b8.hex_a8.Thm_GroundTheory_ProfCoh_cohomologyCores_shapiroMap
import Theorems.hex_03.hex_bf.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resTensorHom_cup
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_e4.hex_65.Thm_GroundTheory_ProfCoh_cohomologyMap_whiskerRight_cup
import Theorems.hex_48.hex_2a.Thm_GroundTheory_ProfCoh_cohomologyRes_eq
import Theorems.hex_b6.hex_00.Thm_GroundTheory_ProfCoh_shapiroMap_eq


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
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : p + q = n)
    (x : cohomology (Rep.res (U : Subgroup G).subtype A) p) (y : cohomology B q) :
    cohomologyCores U (A ⊗ B) n (cohomologyMap (resTensorIso (U : Subgroup G).subtype A B).inv n
        (cup h x (cohomologyRes B U q y))) =
      cup h (cohomologyCores U A p x) y := by
  obtain ⟨z, rfl⟩ : ∃ z, shapiroMap U (Rep.res (U : Subgroup G).subtype A) p z = x :=
    ⟨_, shapiroMap_inv_apply U p x⟩
  have hkey : cohomologyMap (resTensorIso (U : Subgroup G).subtype A B).inv n
      (cup h (shapiroMap U (Rep.res (U : Subgroup G).subtype A) p z) (cohomologyRes B U q y)) =
        shapiroMap U (Rep.res (U : Subgroup G).subtype (A ⊗ B)) n
          (cohomologyMap (coindTensorRight (U : Subgroup G) A B) n (cup h z y)) := by
    rw [shapiroMap_eq, shapiroMap_eq, cohomologyRes_eq, ← cohomologyMapAlong_resTensorHom_cup,
      cohomologyMap_cohomologyMapAlong, cohomologyMapAlong_cohomologyMap,
      coindTensorRight_comp_coindEvalOne]
  rw [hkey, cohomologyCores_shapiroMap, cohomologyCores_shapiroMap, ← ConcreteCategory.comp_apply,
    ← cohomologyMap_comp, coindTensorRight_comp_coindTrace, cohomologyMap_whiskerRight_cup]
end GroundTheory.ProfCoh
