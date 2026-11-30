-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.stmtFP_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:05.154323+00:00
-- url     : https://prove2.me/submissions/f682005d-1e14-4829-90c2-88cd29902d0b

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_3a.hex_c0.Thm_Formalism_MainNotions_flipTwoThree_exists_projection_estimate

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ShareFamilyAtConstant Fm := by
  intro h6 Cn
  obtain ⟨C, hC⟩ := exists_projection_estimate Cn
  obtain ⟨x0, h0⟩ := h6
  exact ⟨C, x0, fun x hx hx1 i => hC _ x (h0 x hx hx1 i)⟩
end Formalism.MainNotions.flipTwoThree
