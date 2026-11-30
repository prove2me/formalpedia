-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familyOpNorm_of_sup_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:15:44.192014+00:00
-- url     : https://prove2.me/submissions/99357dc8-5f17-4845-b48c-7c38bc199d20

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_20.hex_f1.Thm_Formalism_MainNotions_flipTwoThree_slopeEstimate_of_lemmaB_slopeLine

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hS : FamilySupremumBound Fm) (hJ : JetIntF Fm) (h2 : admF2 Fm)
    (h1 : ConclusionF1 Fm) : ConclusionF2 Fm := by
  intro Cn Cd
  obtain ⟨C1, x1, H1⟩ := h1 Cn
  obtain ⟨Cth, x2, H2⟩ := h2 Cn
  obtain ⟨C, hC⟩ := slopeEstimate_of_lemmaB_slopeLine Cn Cd C1
  exact ⟨C, max x1 x2, fun x hx hx1 i => hC _ x Cth (hS x i) (hJ x i)
    (H2 x (le_trans (le_max_right _ _) hx) hx1 i) (H1 x (le_trans (le_max_left _ _) hx) hx1 i)⟩
end Formalism.MainNotions.flipTwoThree
