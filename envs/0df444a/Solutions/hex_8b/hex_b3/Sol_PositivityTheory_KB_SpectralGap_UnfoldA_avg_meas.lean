-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.UnfoldA.avg_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:00.148131+00:00
-- url     : https://prove2.me/submissions/410f3ca2-b683-40ff-8745-3ce6b935891d

import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PUnfoldA
import Theorems.hex_7c.hex_ca.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_finite_Q
import Theorems.hex_3c.hex_2e.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.UnfoldA
open PositivityTheory.KB.SpectralGap
variable {Λ S : Type} [Group Λ] [Group S]
namespace PositivityTheory.KB.SpectralGap.UnfoldA
theorem _root_.solution [MeasurableSpace S] [MeasurableMul S] (j : Λ →* S) (B K : Subgroup Λ)
    (hi : (B.subgroupOf K).index ≠ 0) (u : S → ℝ) (hu : Measurable u) :
    Measurable (avg j B K u) := by
  haveI := finite_Q B K hi
  letI := Fintype.ofFinite (RQ B K)
  have h : avg j B K u = fun x => ((B.subgroupOf K).index : ℝ)⁻¹ *
      ∑ c : RQ B K, u (j ((c.out : K) : Λ) * x) := funext (avg_eq_sum j B K u)
  rw [h]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun c _ => hu.comp (measurable_const_mul _))
end PositivityTheory.KB.SpectralGap.UnfoldA
