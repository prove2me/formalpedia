-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_card_pivotIdx_e9244e73c351
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:08.42652+00:00
-- url     : https://prove2.me/submissions/72ca1dbe-43cb-4b9a-a301-04bb08ac391f

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution (Ψ : Type) [Fintype Ψ] (n : ℕ) :
    Fintype.card (PivotIdx Ψ n) = Fintype.card Ψ * flagDim n := by
  rw [Fintype.card_prod, Fintype.card_sigma]
  congr 1
  have h1 : ∀ a : Fin (n - 1), Fintype.card {b : Fin n // (a : ℕ) < b} = n - 1 - a := by
    intro a
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun b : Fin n => (a : ℕ) < b) = Finset.Ioi (Fin.castLE (Nat.sub_le n 1) a) := by
      ext b
      simp [Fin.lt_def]
    rw [this, Fin.card_Ioi]
    simp
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) (n - 1)]
  have h2 : ∀ m : ℕ, (∑ i ∈ Finset.range m, (m - i)) * 2 = (m + 1) * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [add_mul, ih]
      ring
  have h3 := h2 (n - 1)
  unfold flagDim
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have e : n - 1 + 1 = n := by omega
    rw [e] at h3
    generalize n * (n - 1) = t at h3 ⊢
    generalize (∑ i ∈ Finset.range (n - 1), (n - 1 - i)) = s at h3 ⊢
    omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
