-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.lieModel_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:17:02.214048+00:00
-- url     : https://prove2.me/submissions/43b1a520-d4ff-4f33-8c98-b5600ff03b1b

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (R : Type) [CommRing R]
    (x : Spec (CommRingCat.of R) ⟶ S) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E), Nonempty (LieModel G x E) := by
  letI := LieEx.tanModule x G
  refine ⟨Additive (LieEx.tanSub x G), inferInstance, LieEx.tanModule x G, ⟨?_⟩⟩
  exact
    { pt := fun e => e.toMul.1
      tan := fun e => (LieEx.isTanAt_iff x G _).2 e.toMul.2
      inj := fun e e' h => by
        apply Additive.toMul.injective
        exact Subtype.ext h
      onto := fun v hv => ⟨Additive.ofMul ⟨v, (LieEx.isTanAt_iff x G v).1 hv⟩, rfl⟩
      add := fun _ _ => rfl
      smul := fun _ _ => rfl }
end GlobalTheory.CompanionTheory.Ar
