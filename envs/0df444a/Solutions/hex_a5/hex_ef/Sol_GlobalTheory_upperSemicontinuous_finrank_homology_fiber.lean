-- Prove2me | solution 1 for GlobalTheory.upperSemicontinuous_finrank_homology_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:48.533379+00:00
-- url     : https://prove2.me/submissions/21c65996-1673-4f84-87f6-4afdb408ba99

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_Semicont_nonempty_homology_map_extendScalars_equiv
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
theorem _root_.solution (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (i : ι) :
    UpperSemicontinuous fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i) := by
  have : Module.Finite R (K.sc i).X₂ := inferInstanceAs (Module.Finite R (K.X i))
  have : Module.Finite R (K.sc i).X₃ := inferInstanceAs (Module.Finite R (K.X _))
  have : Module.Projective R (K.sc i).X₃ := inferInstanceAs (Module.Projective R (K.X _))
  convert upperSemicontinuous_finrank_linearMap_homology (K.sc i).f.hom (K.sc i).g.hom
    (congrArg ModuleCat.Hom.hom (K.sc i).zero) using 2 with p
  exact (nonempty_homology_map_extendScalars_equiv _ (K.sc i)).elim fun e => e.finrank_eq
end GlobalTheory
