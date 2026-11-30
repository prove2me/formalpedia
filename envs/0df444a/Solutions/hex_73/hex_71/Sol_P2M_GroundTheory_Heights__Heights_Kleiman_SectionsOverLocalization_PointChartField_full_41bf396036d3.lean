-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PointChartField_full_41bf396036d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:18.862132+00:00
-- url     : https://prove2.me/submissions/2d2ec124-a00b-4992-817d-28e87d907395

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Theorems.hex_58.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rangeCompMap_surjective_b7e7e9b85fb6
import Theorems.hex_6e.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_partDehom_empty_a520698c1921
import Theorems.hex_d8.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_partDehom_insert_cb8e70fd11eb
import Theorems.hex_09.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_eq_range_60df5e2cd928
import Theorems.hex_ae.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_le_zero_of_add_natCast_le_636eb9d4bc94
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace PointChartField
theorem _root_.solution : PointChartField.Statement := by
  intro F _ K _ _ ι Ω _ _ y hdim c hc
  have h0 : ringKrullDim (partDehom (F := F) y c ∅).range = (Fintype.card K : WithBot ℕ∞) := by
    rw [partDehom_empty, ← ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange _).toRingEquiv]
    have := ringKrullDim_eq_of_relDim (Q := mIdealOver F y) (m := 0) hdim
    rw [Nat.zero_add] at this
    exact this
  have hstep : ∀ s : Finset K,
      ringKrullDim (partDehom (F := F) y c s).range + (s.card : WithBot ℕ∞) ≤ Fintype.card K := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert k s hk ih =>
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_comm ((s.card : ℕ) : WithBot ℕ∞) 1,
        ← add_assoc]
      exact (add_le_add (ringKrullDim_partDehom_insert y c hc hk) le_rfl).trans ih
  have hu := hstep Finset.univ
  rw [Finset.card_univ] at hu
  have hle : ringKrullDim (chartRingOver F y c) ≤ 0 := by
    rw [chartRingOver_eq_range]
    exact (ringKrullDim_le_of_surjective _ (rangeCompMap_surjective _ _)).trans (le_zero_of_add_natCast_le hu)
  have : Ring.KrullDimLE 0 (chartRingOver F y c) := Ring.krullDimLE_iff.mpr (by simpa using hle)
  exact Ring.KrullDimLE.isField_of_isDomain
end PointChartField
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
