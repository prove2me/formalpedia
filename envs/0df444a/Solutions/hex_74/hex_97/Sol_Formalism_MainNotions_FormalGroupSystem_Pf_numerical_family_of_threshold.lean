-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.numerical_family_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:02.518649+00:00
-- url     : https://prove2.me/submissions/6e33059e-1a45-47c2-9984-d58ddd90a185

import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
import Theorems.hex_f4.hex_62.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numerical_closed_of_threshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h9 : 9 ≤ C₀) (h : nc_Need3 C₀) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ C₀, Formalism.MainNotions.FormalGroupSystem.NumericalComparisonFamily Fm C₀ := by
  obtain ⟨C, hC⟩ := numerical_closed_of_threshold C₀ h9 h
  exact ⟨C, fun x i => hC _ _ _ _⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
