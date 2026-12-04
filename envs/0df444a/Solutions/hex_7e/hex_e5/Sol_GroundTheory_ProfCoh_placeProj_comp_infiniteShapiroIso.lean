-- Prove2me | solution 1 for GroundTheory.ProfCoh.placeProj_comp_infiniteShapiroIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:45.93552+00:00
-- url     : https://prove2.me/submissions/c8de64e1-baec-411b-8058-e6055e2a5e12

import Mathlib
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_29.hex_a5.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Components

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
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal GroundTheory.Global.IdeleGroup
open scoped Pointwise NumberField.LiesOver NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K F : FiniteSubfield} [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
variable {v : InfinitePlace K.1} (w : v.placesOver F.1)
set_option maxHeartbeats 2000000
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyMap (infiniteProjAboveRep (K := K.1) (L := F.1) v) n ≫ (infiniteShapiroIso v w n).hom =
      infiniteComponent w n := by
  change HomologicalComplex.homologyMap (cochainsMap (infiniteProjAboveRep (K := K.1) (L := F.1) v)) n ≫
      (HomologicalComplex.homologyMap (cochainsMapAlong _ (continuous_subgroup_subtype _)
        (orbitProj (permutesFactors_infiniteUnitsAboveRep v)
          (mem_stabilizer_iff_smul_eq_infinite v w))) n ≫
      HomologicalComplex.homologyMap (cochainsMap (stabRepInfiniteIso v w).hom) n) = _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
end GroundTheory.ProfCoh
