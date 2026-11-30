-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.subst_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:36.178953+00:00
-- url     : https://prove2.me/submissions/998d215d-c5b6-453d-a369-b49b36ebd5a8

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
theorem _root_.solution {K : Type} [Field K] {i : ℕ} {ι : Type} [Fintype ι]
    (c : (Fin i → K) →ₗ[K] (ι → K)) (W : ι → MvPolynomial ι K) (v : Fin i → K) :
    aeval (fun l : Fin i => ∑ j, C (c (Pi.single l 1) j) * W j) (∑ l, C (v l) * X l : MvPolynomial (Fin i) K) =
      ∑ j, C (c v j) * W j := by
  have hv : v = ∑ l, v l • (Pi.single l 1 : Fin i → K) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_mul, aeval_X, algHom_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_smul, algebraMap_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
