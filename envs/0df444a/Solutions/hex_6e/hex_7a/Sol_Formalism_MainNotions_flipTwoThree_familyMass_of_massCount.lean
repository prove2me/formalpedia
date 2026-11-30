-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familyMass_of_massCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:23.208773+00:00
-- url     : https://prove2.me/submissions/87fc4d40-9ddc-437a-ae30-d62fff281e6f

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_18.hex_00.Thm_Formalism_MainNotions_flipTwoThree_baseChange_preserves_unitary_of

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C₀ : ℝ) (h2 : 2 ≤ C₀) (h : MsCountF Fm C₀) : ConclusionF1 Fm := by
  intro Cn
  obtain ⟨C, hC⟩ := baseChange_preserves_unitary_of C₀ h2 Cn
  obtain ⟨x0, h0⟩ := h
  exact ⟨C, x0, fun x hx hx1 i => hC _ x (h0 x hx hx1 i)⟩
end Formalism.MainNotions.flipTwoThree
