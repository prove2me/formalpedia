-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_eq_zero_of_block_89046473b672
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:55:01.162162+00:00
-- url     : https://prove2.me/submissions/d74da472-e8fc-4aec-bea8-75169e1976e9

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
theorem _root_.solution {n j : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hz : ∀ r c : Fin n, (r : ℕ) < j → j ≤ (c : ℕ) → M r c = 0) (a : Fin (n - 1)) (b : Fin n)
    (ha : (a : ℕ) < j) (hb : j ≤ (b : ℕ)) : pivotMinor M a b = 0 := by
  unfold pivotMinor
  refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last a) fun r => ?_
  simp only [Matrix.submatrix_apply, pivotCols, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  exact hz _ _ (by simp only [Fin.val_castLE]; have := r.2; omega) hb
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
