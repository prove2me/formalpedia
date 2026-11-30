-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:28.290852+00:00
-- url     : https://prove2.me/submissions/73156d4d-79e2-4405-b0f4-c04c09f91f2a

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.PullbackElimination
theorem _root_.solution {F : Type} [Field F] [Algebra ℤ F] {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d)
    (c : ∀ k, ι k) (y : (Σ k, ι k) → F) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    aeval y g = (∏ k, y ⟨k, c k⟩ ^ d k) * aeval (fun p => y p / y ⟨p.1, c p.1⟩) g := by
  classical
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : ∏ p : Σ k, ι k, y ⟨p.1, c p.1⟩ ^ m p = ∏ k, y ⟨k, c k⟩ ^ d k := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ∏ i, y ⟨k, c k⟩ ^ m ⟨k, i⟩ = _
    rw [Finset.prod_pow_eq_pow_sum, hg m hm k]
  have key : ∏ p : Σ k, ι k, y p ^ m p =
      (∏ k, y ⟨k, c k⟩ ^ d k) * ∏ p : Σ k, ι k, (y p / y ⟨p.1, c p.1⟩) ^ m p := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← mul_pow, mul_div_cancel₀ _ (hy p.1)]
  rw [key]
  ring
end GroundTheory.Heights₂.Heights.Inter.PullbackElimination
