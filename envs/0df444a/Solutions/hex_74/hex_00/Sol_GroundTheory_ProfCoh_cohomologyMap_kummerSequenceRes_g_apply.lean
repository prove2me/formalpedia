-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_kummerSequenceRes_g_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:40:51.831824+00:00
-- url     : https://prove2.me/submissions/ed10af4f-3fb9-46f5-8c77-eb8743447f82

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply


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
open CategoryTheory Limits
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] (n : ℕ)
  (V : Subgroup Gal(Ksep/K))
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ)
    (y : cohomology (kummerSequenceRes (K := K) (Ksep := Ksep) n V).X₂ i) :
    (cohomologyMap (kummerSequenceRes (K := K) (Ksep := Ksep) n V).g i).hom y = n • y := by
  have h : (kummerSequenceRes (K := K) (Ksep := Ksep) n V).g =
      n • 𝟙 (kummerSequenceRes (K := K) (Ksep := Ksep) n V).X₂ := by
    ext x
    exact (nsmul_id_hom_apply _ n x).trans (nsmul_id_hom_apply _ n x).symm
  rw [h]
  exact cohomologyMap_nsmul_id_apply _ n i y
end GroundTheory.ProfCoh
