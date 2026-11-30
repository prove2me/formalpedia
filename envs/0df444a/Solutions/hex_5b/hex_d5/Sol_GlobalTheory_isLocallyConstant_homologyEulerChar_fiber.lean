-- Prove2me | solution 1 for GlobalTheory.isLocallyConstant_homologyEulerChar_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:58.821131+00:00
-- url     : https://prove2.me/submissions/eaeeb5b3-63d8-417e-9b1b-9d8652dfd298

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_bd.hex_83.Thm_GlobalTheory_isLocallyConstant_sum_finrank_homology_fiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution [c.EulerCharSigns]
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) :
    IsLocallyConstant fun p : PrimeSpectrum R =>
      (((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homologyEulerChar := by
  convert isLocallyConstant_sum_finrank_homology_fiber K s hs using 2 with p
  refine HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ s
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi => ?_)
  have := ModuleCat.isZero_iff_subsingleton.1
    (ShortComplex.isZero_homology_of_isZero_X₂
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).sc i) ((ModuleCat.extendScalars _).map_isZero (hs i hi)))
  exact @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ this
end GlobalTheory
