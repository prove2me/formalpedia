-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_monomial_412f60d50f7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:16:53.307404+00:00
-- url     : https://prove2.me/submissions/a7bb11fa-b18d-4045-9800-3c7c97f1d9c5

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_71.hex_87.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_monomial_eq_3a870ea8517f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution (j : ℕ) (m : (Σ k, ι k) →₀ ℕ) (c : ℤ) :
    killBlocksBelow j (monomial m c : MRing ι) =
      if ∀ p ∈ m.support, ¬ ((Fintype.equivFin K p.1 : Fin _) : ℕ) < j then monomial m c else 0 := by
  rw [killBlocksBelow, coe_eval₂Hom, eval₂_monomial]
  split_ifs with h
  · rw [monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [if_neg (h p hp)]
  · push Not at h
    obtain ⟨p, hp, hlt⟩ := h
    rw [Finsupp.prod, Finset.prod_eq_zero hp, mul_zero]
    rw [if_pos hlt, zero_pow (Finsupp.mem_support_iff.mp hp)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
