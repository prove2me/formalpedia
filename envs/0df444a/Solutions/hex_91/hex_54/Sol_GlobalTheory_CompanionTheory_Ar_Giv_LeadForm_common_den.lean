-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:30:57.242839+00:00
-- url     : https://prove2.me/submissions/ffaea9fb-47f7-432a-9058-23d37ca69d94

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (S : Submonoid R) (M : Submodule R V)
    (Y : Finset V) [DecidableEq V] (h : ∀ y ∈ Y, ∃ s ∈ S, s • y ∈ M) : ∃ s ∈ S, ∀ y ∈ Y, s • y ∈ M := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert a Y _ ih =>
    obtain ⟨s, hs, hsY⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨u, hu, hua⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨s * u, mul_mem hs hu, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_smul]; exact M.smul_mem _ hua
    · rw [mul_comm, mul_smul]; exact M.smul_mem _ (hsY y hy)
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
