-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:05.380211+00:00
-- url     : https://prove2.me/submissions/d12cc37e-ddcf-4d46-abec-a21d8f08057a

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_93.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chart_inv_mem_4c50d429412d
import Theorems.hex_ae.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_twist_sub_line_0c716349af94
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (hj : y j ≠ 0) (Q : LineBundle S y) (c : ℤ) :
    ∃ f : K, f ≠ 0 ∧ ∀ z, z ∈ (Q.twist (twistSys S y c)).secs ↔
      ∃ a ∈ chartRing S y (singleChart hj), z = a * f := by
  obtain ⟨f, hf, hL⟩ := twist_sub_line hdim hj Q c (singleChart hj)
  refine ⟨f, hf, fun z => ⟨fun hz => (hL z).mp ?_, fun hz => ?_⟩⟩
  · rw [SubSystem.secs, Submodule.mem_iInf] at hz
    exact hz (singleChart hj)
  · rw [SubSystem.secs, Submodule.mem_iInf]
    intro I
    change z ∈ (Q.twist (twistSys S y c)).sub I
    let U : Chart y := ⟨(singleChart hj).1 ∪ I.1, I.2.1.mono Finset.subset_union_right,
      Finset.union_subset (singleChart hj).2.2 I.2.2⟩
    obtain ⟨g, hg, hLU⟩ := twist_sub_line hdim hj Q c U
    obtain ⟨h, hh, hLI⟩ := twist_sub_line hdim hj Q c I
    obtain ⟨b, hb, hfb⟩ := (hLU f).mp ((Q.twist (twistSys S y c)).mono _ U Finset.subset_union_left f
      ((hL f).mpr ⟨1, one_mem _, (one_mul f).symm⟩))
    obtain ⟨d, hd, hhd⟩ := (hLU h).mp ((Q.twist (twistSys S y c)).mono I U Finset.subset_union_right h
      ((hLI h).mpr ⟨1, one_mem _, (one_mul h).symm⟩))
    obtain ⟨a, ha, rfl⟩ := hz
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hhd
      exact hh hhd
    refine (hLI _).mpr ⟨a * b * d⁻¹, mul_mem (mul_mem ha hb) (chart_inv_mem hdim hj hd), ?_⟩
    rw [hfb, hhd]
    field_simp
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
