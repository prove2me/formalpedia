-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_mul_oneBlockForms_fa474e575734
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:28.483951+00:00
-- url     : https://prove2.me/submissions/0ede5f3c-f583-45e9-8b31-2eadbee8167a

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K] {e r : ℕ}
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (om : Module.Basis (Fin (e + 1)) ℤ (𝓞 K))
    (g : Fin (oneBlockSize e r + 1) → ℂ) (τ : K →+* ℂ) (j : Fin (r + 1)) :
    ∑ b, g b * τ (oneBlockForms om b j) = ∑ a, g ((oneBlockIndex e r).symm (a, j)) * τ ((om a : 𝓞 K) : K) := by
  rw [← (oneBlockIndex e r).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [oneBlockForms]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [oneBlockForms, Ne.symm hj']
  · simp
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
