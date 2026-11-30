-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.ev_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:21.036121+00:00
-- url     : https://prove2.me/submissions/1ac314c9-769e-4882-8146-85d0d71c293f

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
theorem _root_.solution {T B : Type} [Fintype T] [CommRing B] (p q : B) (x y : T → B) (d n : ℕ)
    (f : MRing (stackedBlocks T)) (hf : IsMultiHomog f (bidegree d n)) :
    ev (fun t => p * x t) (fun t => q * y t) f = p ^ d * q ^ n * ev x y f := by
  classical
  simp only [ev, coe_eval₂Hom]
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hf m hm (Sum.inl ())
  have h2 := hf m hm (Sum.inr ())
  simp only [bidegree, Sum.elim_inl, Sum.elim_inr] at h1 h2
  simp only [Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_unique]
  have h1' : ∑ t, m ⟨Sum.inl default, t⟩ = d := h1
  have h2' : ∑ t, m ⟨Sum.inr default, t⟩ = n := h2
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  erw [h1', h2']
  ring
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
