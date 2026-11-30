-- Prove2me | solution 1 for GlobalTheory.Semicont.nonempty_extendScalars_obj_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:05.80658+00:00
-- url     : https://prove2.me/submissions/40e10660-2e68-4f66-b485-b4fa4579b4eb

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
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
    [CommRing A] [inst : Algebra R A] (M : ModuleCat.{v} R) :
    Nonempty ((ModuleCat.extendScalars (algebraMap R A)).obj M ≃ₗ[A] A ⊗[R] M) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* A, inst = φ.toAlgebra :=
    ⟨algebraMap R A, Algebra.algebra_ext _ _ fun _ => rfl⟩
  exact ⟨LinearEquiv.refl _ _⟩
end GlobalTheory.Semicont
