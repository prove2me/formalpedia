-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familyPropZ_first_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:40:31.441431+00:00
-- url     : https://prove2.me/submissions/5e062789-37ee-4fd1-87c9-2aa46343d829

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_16.hex_89.Thm_Formalism_MainNotions_flipTwoThree_heckeValue_estimate_of_record_value

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h1 : admF1 Fm) (h2 : admF2 Fm) (hZ : ConclusionF2 Fm) (hP : FamilyProjectionEstimate Fm) :
    FamilyEstimateFour Fm := by
  intro Cn Cd
  obtain ⟨Cper, x1, a1⟩ := h1 Cn
  obtain ⟨Cth, x2, a2⟩ := h2 Cn
  obtain ⟨C2, x3, a3⟩ := hZ Cn Cd
  obtain ⟨CP, x4, a4⟩ := hP Cn
  obtain ⟨C, hC⟩ := heckeValue_estimate_of_record_value Cn Cd Cper Cth C2 CP
  refine ⟨C, max (max x1 x2) (max x3 x4), fun x hx hx1 i => ?_⟩
  have b1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have b2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have b3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have b4 : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  exact hC _ x (a1 x b1 hx1 i) (a2 x b2 hx1 i) (a3 x b3 hx1 i) (a4 x b4 hx1 i)
end Formalism.MainNotions.flipTwoThree
