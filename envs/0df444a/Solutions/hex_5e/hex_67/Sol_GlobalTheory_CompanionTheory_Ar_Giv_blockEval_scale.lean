-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.blockEval_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:59.217437+00:00
-- url     : https://prove2.me/submissions/f3fa1913-2d2f-49d3-b3f7-08d4138eaa12

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {T : Type} [Fintype T]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {R : Type} [CommRing R] (P Q : T → R) (l μ : R) {d e : ℕ}
    {f : MRing (stackedBlocks T)} (hf : IsMultiHomog f (bidegree d e)) :
    blockEval (fun t => l * P t) (fun t => μ * Q t) f = l ^ d * μ ^ e * blockEval P Q f := by
  classical
  simp only [blockEval, coe_eval₂Hom]
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ t : T, m ⟨Sum.inl (), t⟩ = d := hf m hm (Sum.inl ())
  have h2 : ∑ t : T, m ⟨Sum.inr (), t⟩ = e := hf m hm (Sum.inr ())
  have key : ∏ s, blockVal (fun t => l * P t) (fun t => μ * Q t) s ^ m s =
      l ^ d * μ ^ e * ∏ s, blockVal P Q s ^ m s := by
    rw [Fintype.prod_sigma, Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Fintype.prod_unique]
    change (∏ t : T, (l * P t) ^ m ⟨Sum.inl (), t⟩) * (∏ t : T, (μ * Q t) ^ m ⟨Sum.inr (), t⟩) =
      l ^ d * μ ^ e * ((∏ t : T, P t ^ m ⟨Sum.inl (), t⟩) * ∏ t : T, Q t ^ m ⟨Sum.inr (), t⟩)
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
    ring
  rw [key]
  ring
end GlobalTheory.CompanionTheory.Ar.Giv
