-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:54:33.327194+00:00
-- url     : https://prove2.me/submissions/c2399270-298d-48ab-a84d-e30f9a79df58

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
theorem _root_.solution {n j : ℕ} (h : j ≤ n) (M : Matrix (Fin n) (Fin n) R) (a : Fin (j - 1)) (b : Fin j)
    (A : Fin (n - 1)) (B : Fin n) (hA : (A : ℕ) = a) (hB : (B : ℕ) = b) :
    pivotMinor M A B = pivotMinor (topLeft h M) a b := by
  obtain ⟨A, hA'⟩ := A
  obtain ⟨B, hB'⟩ := B
  simp only at hA hB
  subst hA hB
  unfold pivotMinor
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply, topLeft, pivotCols]
  split_ifs <;> congr 1
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
