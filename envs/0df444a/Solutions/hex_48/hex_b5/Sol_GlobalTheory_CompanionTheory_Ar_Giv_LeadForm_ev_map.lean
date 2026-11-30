-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.ev_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:17.011361+00:00
-- url     : https://prove2.me/submissions/75641667-b99d-400e-ad82-d57197a2cca8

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
theorem _root_.solution {T B B' : Type} [Fintype T] [CommRing B] [CommRing B'] (h : B →+* B') (x y : T → B)
    (f : MRing (stackedBlocks T)) : h (ev x y f) = ev (fun t => h (x t)) (fun t => h (y t)) f := by
  have : h.comp (ev x y) = ev (fun t => h (x t)) (fun t => h (y t)) := by
    refine MvPolynomial.ringHom_ext (by simp [ev]) ?_
    rintro ⟨⟨⟩ | ⟨⟩, t⟩ <;> simp [ev]
  exact congrArg (fun g => g f) this
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
