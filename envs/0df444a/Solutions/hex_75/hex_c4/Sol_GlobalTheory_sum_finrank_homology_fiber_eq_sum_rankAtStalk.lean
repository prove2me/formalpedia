-- Prove2me | solution 1 for GlobalTheory.sum_finrank_homology_fiber_eq_sum_rankAtStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:06.330187+00:00
-- url     : https://prove2.me/submissions/11115f42-3769-423c-9658-8f4356ed119a

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_ad.hex_a6.Thm_GlobalTheory_sum_finrank_homology_extendScalars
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
    (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) (p : PrimeSpectrum R) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i) = ∑ i ∈ s, (c.χ i : ℤ) * Module.rankAtStalk (R := R) (K.X i) p := by
  rw [sum_finrank_homology_extendScalars K s hs]
  exact Finset.sum_congr rfl fun i _ => by rw [Module.rankAtStalk_eq]
end GlobalTheory
