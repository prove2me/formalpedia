-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.unfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:13.174142+00:00
-- url     : https://prove2.me/submissions/ba6acc96-c4df-41cd-aff4-fa2d3399f163

import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PUnfoldA
import Definitions.hex_f9.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PUnfoldB
import Definitions.hex_7d.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PUnfold
import Theorems.hex_f4.hex_a9.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_linv
import Theorems.hex_8b.hex_b3.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_meas
import Theorems.hex_a0.hex_84.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_of_linv
import Theorems.hex_ce.hex_dc.Thm_PositivityTheory_KB_SpectralGap_UnfoldA_avg_tower
import Theorems.hex_98.hex_0c.Thm_PositivityTheory_KB_SpectralGap_UnfoldB_unfold_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
namespace PositivityTheory.KB.SpectralGap
theorem _root_.solution : Unfold := by
  intro Λ S _ _ _ _ _ μ _ j hj B K hBK hi
  exact ⟨fun u hu => UnfoldA.avg_linv j B K hi u hu, fun u hu => UnfoldA.avg_of_linv j B K hi u hu,
    fun u hu => UnfoldA.avg_meas j B K hi u hu,
    fun E hBE hEK u hu => UnfoldA.avg_tower j B E K hBE hEK hi u hu,
    UnfoldB.unfold_fd Λ S μ j hj B K hBK hi⟩
end PositivityTheory.KB.SpectralGap
