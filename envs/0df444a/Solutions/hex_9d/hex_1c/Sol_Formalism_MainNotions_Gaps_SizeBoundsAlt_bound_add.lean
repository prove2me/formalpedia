-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.bound_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:51:27.818354+00:00
-- url     : https://prove2.me/submissions/adf0944e-3817-4b5e-8f21-0cfe62fc3b59

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_7a.hex_fb.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sum_support_eq_sum_of_support_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
variable {inc n}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (h0 : ∀ w, n w 0 = 0) (hadd : ∀ w x y, n w (x + y) ≤ n w x + n w y) {w : W}
    {p q : MvPolynomial ι R} {B B' : ℝ} (hp : Bd inc n w p B) (hq : Bd inc n w q B') :
    Bd inc n w (p + q) (B + B') := by
  classical
  obtain ⟨c, c1, c2⟩ := hp
  obtain ⟨c', c1', c2'⟩ := hq
  refine ⟨c + c', fun β => by rw [Finsupp.add_apply, map_add, c1, c1', MvPolynomial.coeff_add], ?_⟩
  rw [sum_support_eq_sum_of_support_subset (h0 w) (c + c') _ Finsupp.support_add]
  rw [sum_support_eq_sum_of_support_subset (h0 w) c _ (Finset.subset_union_left (s₂ := c'.support))] at c2
  rw [sum_support_eq_sum_of_support_subset (h0 w) c' _ (Finset.subset_union_right (s₁ := c.support))] at c2'
  refine le_trans ?_ (add_le_add c2 c2')
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun β _ => by rw [Finsupp.add_apply]; exact hadd _ _ _
end Formalism.MainNotions.Gaps.SizeBoundsAlt
