-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_aeval_homogN_fa2ddce604a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:52.332974+00:00
-- url     : https://prove2.me/submissions/c20c36c3-991d-4673-866f-0c2d55c501a1

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg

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
open GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
theorem _root_.solution {F : Type} [Field F] (c : ∀ k, ι k) (N : ℕ) (f : MRing ι)
    (hN : f.totalDegree ≤ N) (w : (Σ k, ι k) → F) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    aeval w (homogN c N f) = (∏ p : Σ k, ι k, w ⟨p.1, c p.1⟩) ^ N *
      aeval (fun p ↦ w p / w ⟨p.1, c p.1⟩) f := by
  classical
  have hsum : aeval (fun p ↦ w p / w ⟨p.1, c p.1⟩) f =
      ∑ m ∈ f.support, aeval (fun p ↦ w p / w ⟨p.1, c p.1⟩) (monomial m (coeff m f)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hsum, Finset.mul_sum, homogN, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : ∀ p, m p ≤ N := fun p ↦
    ((monomial_le_degreeOf p hm).trans (degreeOf_le_totalDegree f p)).trans hN
  rw [map_mul, aeval_C, map_prod, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hle p)
  rw [map_mul, map_pow, map_pow, aeval_X, aeval_X, div_pow, he, Nat.add_sub_cancel_left, pow_add]
  rw [mul_comm (w ⟨p.1, c p.1⟩ ^ m p), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hw p.1)),
    mul_comm]
end GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
