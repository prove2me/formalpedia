-- Prove2me | solution 1 for GlobalTheory.T.finite_of_locally_finite_free_localizations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:57.950272+00:00
-- url     : https://prove2.me/submissions/7d0d7e33-0a66-482c-86e4-23ec052a8769

import Mathlib
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizations
import Mathlib
import Definitions.hex_66.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizationsStatement
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_LocFreeProj_finite_projective_of_locally_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], (∀ q : PrimeSpectrum R, ∃ r : R, r ∉ q.asIdeal ∧ ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F) (_ : Module (Localization.Away r) F) (_ : IsScalarTower R (Localization.Away r) F) (_ : Module.Finite (Localization.Away r) F) (_ : Module.Free (Localization.Away r) F) (ϕ : M →ₗ[R] F), IsLocalizedModule (Submonoid.powers r) ϕ) → Module.Finite R M ∧ Module.Projective R M := by
  first | exact @GlobalTheory.LocFreeProj.finite_projective_of_locally_free | exact GlobalTheory.LocFreeProj.finite_projective_of_locally_free | (intros; apply GlobalTheory.LocFreeProj.finite_projective_of_locally_free <;> assumption)
end _root_.GlobalTheory.T
