-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerInvZ_eq_inv_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:54:42.488349+00:00
-- url     : https://prove2.me/submissions/90647514-a6b5-4dbb-ad67-e87185bb0199

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
import Theorems.hex_5f.hex_06.Thm_GroundTheory_ProfCoh_brauerInvZ_cohomologyULiftIntAddEquiv
import Theorems.hex_95.hex_13.Thm_GroundTheory_ProfCoh_brauerInv_brauerRes
import Theorems.hex_40.hex_8a.Thm_GroundTheory_ProfCoh_brauerRes_eq
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_9d.hex_c0.Thm_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomologyMapAlong
import Theorems.hex_8b.hex_01.Thm_GroundTheory_ProfCoh_localClassFormationZ_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
section Discrete
end Discrete
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Open
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
end Open
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Open
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
end Open
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Formation
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  [ValuativeRel Ksep] [TopologicalSpace Ksep] [IsValuativeTopology Ksep] [ValuativeExtension K Ksep]
end Formation
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Restriction
variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]
end Restriction
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Open
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
end Open
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Open
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
end Open
end GroundTheory.ProfCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
section Open
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]
end Open
end GroundTheory.ProfCoh
end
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
theorem solution (x : cohomology (galUnitsZ K Ω) 2) :
    brauerInvZ K Ω x = (localClassFormationZ K Ω).inv ⊤
      ((cohomologyRes (galUnitsZ K Ω) ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) 2).hom x) := by
  obtain ⟨y, rfl⟩ := (cohomologyULiftIntAddEquiv (galUnits.{0} K Ω) 2).surjective x
  rw [brauerInvZ_cohomologyULiftIntAddEquiv, localClassFormationZ_inv]
  have e := cohomologyULiftIntAddEquiv_cohomologyMapAlong (galUnits.{0} K Ω)
    (((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))).subtype (continuous_subgroup_subtype _)
    (𝟙 (Rep.res (((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))).subtype (galUnits.{0} K Ω)))
    (𝟙 (Rep.res (((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))).subtype (galUnitsZ K Ω)))
    (fun _ => rfl) 2 y
  refine Eq.trans ?_ (congrArg (localInv K Ω ⊤)
    ((congrArg (cohomologyULiftIntAddEquiv (Rep.res (((⊤ : OpenSubgroup Gal(Ω/K)) :
      Subgroup Gal(Ω/K))).subtype (galUnits.{0} K Ω)) 2).symm e.symm).trans
      (AddEquiv.symm_apply_apply _ _))).symm
  rw [localInv_apply]
  have : IsSepClosure (fixedField ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))) Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K _ Ω⟩
  have : IsGalois (fixedField ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))) Ω :=
    IsGalois.tower_top_of_isGalois K _ Ω
  have hres : (openCohomologyIso (⊤ : OpenSubgroup Gal(Ω/K)) 2).hom.hom
      ((cohomologyMapAlong (((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))).subtype
        (continuous_subgroup_subtype _) (𝟙 _) 2).hom y) =
      (brauerRes K (fixedField ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))) Ω).hom y := by
    rw [openCohomologyIso_hom, ← ModuleCat.comp_apply, ← cohomologyMapAlong_comp, brauerRes_eq]
    congr 1
  have hrank : Module.finrank K (fixedField ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K))) = 1 := by
    rw [← index_openSubgroup]
    exact Subgroup.index_top
  rw [hres, brauerInv_brauerRes, hrank, one_smul]
