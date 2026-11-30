-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chart_inv_mem_4c50d429412d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:20.807231+00:00
-- url     : https://prove2.me/submissions/00c1b0f4-754b-4d0c-a531-98b8f6a55718

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_56.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_isField_dehomAt_range_59fabdde0e29
import Theorems.hex_c5.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_range_le_178b02d29959
import Theorems.hex_08.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) {z : K} (hz : z ∈ chartRing S y (singleChart hj)) : z⁻¹ ∈ chartRing S y (singleChart hj) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [inv_zero]
    exact zero_mem _
  have hF := isField_dehomAt_range hdim hj
  have hb : (⟨z, chartRing_le_dehomAt_range hdim hj _ hz⟩ : (dehomAt S y j).range) ≠ 0 :=
    fun h => hz0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := hF.mul_inv_cancel hb
  have : (c : K) = z⁻¹ := by
    have := congrArg Subtype.val hc
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact (eq_inv_of_mul_eq_one_right this)
  rw [← this]
  exact dehomAt_range_le j hj c.2
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
