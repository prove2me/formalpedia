-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:58:23.115743+00:00
-- url     : https://prove2.me/submissions/07a07e2d-3551-449f-80ae-6ba4c3844cd7

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_e2.hex_22.Thm_P2M_GroundTheory_Heights__Heights_ObjectsHeight_finsum_log_gaussNorm_2b096fa7246f
import Theorems.hex_de.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_ObjectsHeight_mahler_eq_chowMean_15919a81f341
import Theorems.hex_4f.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_ObjectsHeight_ofPointMatrix_norm_fe0404d8d94b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S) {e δ : ℕ}
    (f : MvPolynomial (Fin (e + 1) × Fin n) ℚ) :
    chowHtAt (ObjectsHeight.ofPointMatrix S hS) (e + 1) δ f = IndefiniteRowSideFullHecke.ArithBezout.chowHeight S f δ := by
  have hw : Height.totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have hmult : (default : InfinitePlace ℚ).mult = 1 := by
    have := NumberField.totalWeight_eq_sum_mult (K := ℚ)
    rw [hw, Fintype.sum_unique] at this
    exact this.symm
  have hσ : (default : InfinitePlace ℚ).embedding = Rat.castHom ℂ := Subsingleton.elim _ _
  unfold chowHtAt IndefiniteRowSideFullHecke.ArithBezout.chowHeight ReciprocityTheory.ChartRestriction.G.Geo.chowHt ReciprocityTheory.ChartRestriction.G.Geo.chowHeightOfForm
  rw [ObjectsHeight.finsum_log_gaussNorm, Fintype.sum_unique, hmult, hw, hσ,
    ObjectsHeight.mahler_eq_chowMean S hS _ (ObjectsHeight.ofPointMatrix_norm S hS)]
  simp only [ReciprocityTheory.ChartRestriction.G.Geo.logMean, IndefiniteRowSideFullHecke.ArithBezout.chowMean]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
