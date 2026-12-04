-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCores_cupCharClassProf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:00.360654+00:00
-- url     : https://prove2.me/submissions/4246573f-d6b2-4365-85a4-10c85153fe86

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Mathlib
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_53.hex_a6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolNorm
import Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_charClassProf
import Theorems.hex_73.hex_c2.Thm_GroundTheory_ProfCoh_cohomologyCores_H0Iso_inv
import Theorems.hex_f8.hex_75.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyCores
import Theorems.hex_ad.hex_71.Thm_GroundTheory_ProfCoh_cohomologyCores_cup_cohomologyRes
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp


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
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : OpenSubgroup G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep ℤ G) [IsDiscreteRep A] (χ : Additive G →ₜ+ QZ)
    (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    (cohomologyCores U A 2).hom ((cupCharClassProf (Rep.res (U : Subgroup G).subtype A)
        (contCharComp χ (U : Subgroup G).subtype (continuous_subgroup_subtype _))).hom a) =
      (cupCharClassProf A χ).hom (invariantsNorm U A a) := by
  have hres : charClassProf (contCharComp χ (U : Subgroup G).subtype (continuous_subgroup_subtype _)) =
      (cohomologyRes (Rep.trivial ℤ G ℤ) (U : Subgroup G) 2).hom (charClassProf χ) :=
    (cohomologyMapAlong_charClassProf (U : Subgroup G).subtype (continuous_subgroup_subtype _) χ).symm
  have : IsDiscreteRep (Rep.res (U : Subgroup G).subtype (Rep.trivial ℤ G ℤ)) :=
    isDiscreteRep_res_subtype _ _
  have : IsDiscreteRep (Rep.res (U : Subgroup G).subtype A ⊗
      Rep.res (U : Subgroup G).subtype (Rep.trivial ℤ G ℤ)) := isDiscreteRep_tensor _ _
  have hρ : ∀ x : cohomology (Rep.res (U : Subgroup G).subtype A ⊗
      Rep.res (U : Subgroup G).subtype (Rep.trivial ℤ G ℤ)) 2,
      (cohomologyMap (ρ_ (Rep.res (U : Subgroup G).subtype A)).hom 2).hom x =
        (cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map (ρ_ A).hom) 2).hom
          ((cohomologyMap (resTensorIso (U : Subgroup G).subtype A (Rep.trivial ℤ G ℤ)).inv 2).hom x) :=
    fun x => ConcreteCategory.congr_hom (cohomologyMap_comp
      (resTensorIso (U : Subgroup G).subtype A (Rep.trivial ℤ G ℤ)).inv
      ((Rep.resFunctor (U : Subgroup G).subtype).map (ρ_ A).hom) 2) x
  change (cohomologyCores U A 2).hom ((cohomologyMap (ρ_ (Rep.res (U : Subgroup G).subtype A)).hom 2).hom
      (cup (zero_add 2) ((H0Iso (Rep.res (U : Subgroup G).subtype A)).inv.hom a)
        (charClassProf (contCharComp χ (U : Subgroup G).subtype (continuous_subgroup_subtype _))))) =
    (cohomologyMap (ρ_ A).hom 2).hom (cup (zero_add 2) ((H0Iso A).inv.hom (invariantsNorm U A a))
      (charClassProf χ))
  rw [hres]
  change (cohomologyCores U A 2).hom ((cohomologyMap (ρ_ (Rep.res (U : Subgroup G).subtype A)).hom 2).hom
      (cup (B := Rep.res (U : Subgroup G).subtype (Rep.trivial ℤ G ℤ)) (zero_add 2)
        ((H0Iso (Rep.res (U : Subgroup G).subtype A)).inv.hom a)
        ((cohomologyRes (Rep.trivial ℤ G ℤ) (U : Subgroup G) 2).hom (charClassProf χ)))) =
    (cohomologyMap (ρ_ A).hom 2).hom (cup (zero_add 2) ((H0Iso A).inv.hom (invariantsNorm U A a))
      (charClassProf χ))
  rw [hρ, ← cohomologyMap_cohomologyCores]
  have hp := cohomologyCores_cup_cohomologyRes U (A := A) (B := Rep.trivial ℤ G ℤ) (zero_add 2)
    ((H0Iso (Rep.res (U : Subgroup G).subtype A)).inv.hom a) (charClassProf χ)
  rw [cohomologyCores_H0Iso_inv] at hp
  exact congrArg (cohomologyMap (ρ_ A).hom 2).hom hp
end GroundTheory.ProfCoh
