-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:16.688241+00:00
-- url     : https://prove2.me/submissions/4dde81eb-8202-4167-9692-05dc00905dce

import Mathlib
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_7e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
import Theorems.hex_84.hex_57.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_tVar_ne_zero_13978a92df52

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
theorem _root_.solution (τ : Ψ) (k : ℕ) : ∏ a : Fin (k + 1), rowFac Ψ N τ a = tVar Ψ N τ k := by
  induction k with
  | zero => simp [rowFac]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, rowFac, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    field_simp [tVar_ne_zero Ψ N τ k]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
