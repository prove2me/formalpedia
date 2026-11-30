-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_block_f5f46acb9a70
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:05.760366+00:00
-- url     : https://prove2.me/submissions/539b0720-10dc-4bec-b182-89732db82705

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable {R : Type} [CommRing R]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution {n j : ℕ} (h : j ≤ n) (M : Matrix (Fin n) (Fin n) R)
    (hz : ∀ r c : Fin n, (r : ℕ) < j → j ≤ (c : ℕ) → M r c = 0) (a : Fin (n - j - 1)) (b : Fin (n - j))
    (A : Fin (n - 1)) (B : Fin n) (hA : (A : ℕ) = j + a) (hB : (B : ℕ) = j + b) :
    pivotMinor M A B = (topLeft h M).det * pivotMinor (botRight h M) a b := by
  obtain ⟨A, hA'⟩ := A
  obtain ⟨B, hB'⟩ := B
  simp only at hA hB
  subst hA hB
  unfold pivotMinor
  let e : Fin j ⊕ Fin ((a : ℕ) + 1) ≃ Fin (j + (a : ℕ) + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _).symm)
  rw [← Matrix.det_submatrix_equiv_self e]
  have key : (M.submatrix (Fin.castLE (by omega)) (pivotCols (⟨j + a, hA'⟩ : Fin (n - 1)) ⟨j + b, hB'⟩)).submatrix e e =
      Matrix.fromBlocks (topLeft h M) 0
        ((M.submatrix (Fin.castLE (by omega)) (pivotCols (⟨j + a, hA'⟩ : Fin (n - 1)) ⟨j + b, hB'⟩)).submatrix e e).toBlocks₂₁
        ((botRight h M).submatrix (Fin.castLE (by have := a.2; omega)) (pivotCols a b)) := by
    ext (r | r) (c | c)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, topLeft, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, pivotCols]
      rw [dif_pos (by simp; omega)]
      congr 1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, pivotCols]
      split_ifs with hc
      · exact hz _ _ (by simp) (by simp)
      · exact hz _ _ (by simp) (by simp)
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, botRight, e, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, pivotCols]
      split_ifs with h1 h2 h2
      · congr 1
      · simp at h1; omega
      · simp at h1; omega
      · congr 1
  rw [key, Matrix.det_fromBlocks_zero₁₂]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
