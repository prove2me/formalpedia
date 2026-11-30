-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocRing_isMultiHomog_coordPow_1bf5c2991c29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T07:26:22.007603+00:00
-- url     : https://prove2.me/submissions/345d99a1-5222-4281-8771-1499c9251dfd

import Mathlib
import Definitions.hex_0c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IdDeg
import Definitions.hex_1f.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LocRing
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Theorems.hex_35.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocRing_isMultiHomog_of_wh_0bf1ee924af7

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.Inter.SemilocRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.SemilocRing
theorem _root_.solution (i : ∀ k, ι k) (α : K → ℕ) :
    IsMultiHomog (∏ k, (X ⟨k, i k⟩ : MRing ι) ^ α k) α := by
  have h : IsWeightedHomogeneous (blkW (ι := ι)) (∏ k, (X ⟨k, i k⟩ : MRing ι) ^ α k)
      (∑ k, α k • blkW (ι := ι) ⟨k, i k⟩) :=
    IsWeightedHomogeneous.prod _ _ _ fun k _ => (isWeightedHomogeneous_X ℤ _ _).pow (α k)
  have e : (∑ k, α k • blkW (ι := ι) ⟨k, i k⟩) = α := by
    funext k
    simp only [blkW, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e] at h
  exact isMultiHomog_of_wh h
end GroundTheory.Heights₂.Heights.Inter.SemilocRing
