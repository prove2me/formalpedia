-- Prove2me | solution 1 for GlobalTheory.sum_finrank_homology_extendScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:28.605157+00:00
-- url     : https://prove2.me/submissions/dc6c87d3-e6f3-4205-a92b-8ad7874ef146

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_60.hex_76.Thm_GlobalTheory_Semicont_nonempty_extendScalars_obj_equiv
import Theorems.hex_fc.hex_2a.Thm_GlobalTheory_Semicont_sum_finrank_homology_eq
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
    (K : HomologicalComplex (ModuleCat.{v} R) c) [∀ i, Module.Finite R (K.X i)]
    (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) (k : Type w) [Field k] [Algebra R k] :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k
      ((((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex c).obj K).homology i) =
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k (k ⊗[R] K.X i) := by
  have : ∀ i, Module.Finite k
      ((((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex c).obj K).X i) :=
    fun i => (nonempty_extendScalars_obj_equiv k (K.X i)).elim fun e => Module.Finite.equiv e.symm
  rw [sum_finrank_homology_eq _ s
    fun i hi => (ModuleCat.extendScalars (algebraMap R k)).map_isZero (hs i hi)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  exact (nonempty_extendScalars_obj_equiv k (K.X i)).elim fun e => e.finrank_eq
end GlobalTheory
