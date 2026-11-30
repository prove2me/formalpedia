-- Prove2me | solution 1 for GlobalTheory.Semicont.nonempty_homology_map_extendScalars_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:22.474992+00:00
-- url     : https://prove2.me/submissions/893fc628-6f2a-40e7-b296-648b3c73ed69

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_2a.hex_35.Thm_GlobalTheory_Semicont_nonempty_homology_equiv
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
open GlobalTheory.Semicont
open CategoryTheory Limits
universe v u₁ u₂
namespace GlobalTheory.Semicont
theorem _root_.solution {R : Type u₁} (A : Type u₂) [CommRing R]
    [CommRing A] [inst : Algebra R A] (S : ShortComplex (ModuleCat.{v} R)) :
    Nonempty ((S.map (ModuleCat.extendScalars (algebraMap R A))).homology ≃ₗ[A]
      (LinearMap.ker (S.g.hom.baseChange A) ⧸
        (LinearMap.range (S.f.hom.baseChange A)).submoduleOf
          (LinearMap.ker (S.g.hom.baseChange A)))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* A, inst = φ.toAlgebra :=
    ⟨algebraMap R A, Algebra.algebra_ext _ _ fun _ => rfl⟩
  exact nonempty_homology_equiv (S.map (ModuleCat.extendScalars φ))
end GlobalTheory.Semicont
