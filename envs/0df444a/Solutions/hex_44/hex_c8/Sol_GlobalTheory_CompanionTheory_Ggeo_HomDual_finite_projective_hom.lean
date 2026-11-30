-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.HomDual.finite_projective_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:10.720948+00:00
-- url     : https://prove2.me/submissions/19d5bad8-3719-4f85-9548-499aa6bf262b

import Mathlib
import Definitions.hex_d6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.HomDual
namespace GlobalTheory.CompanionTheory.Ggeo.HomDual
theorem _root_.solution : ∀ (R P : Type) [CommRing R] (f : R) [AddCommGroup P] [Module R P]
    [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
    [Module.Finite (Localization.Away f) P] [Module.Projective (Localization.Away f) P],
    Module.Finite (Localization.Away f) (P →ₗ[R] Localization.Away f) ∧
      Module.Projective (Localization.Away f) (P →ₗ[R] Localization.Away f) := by
  intro R P _ f _ _ _ _ _ _
  let e := homEquivDual R P f
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
end GlobalTheory.CompanionTheory.Ggeo.HomDual
