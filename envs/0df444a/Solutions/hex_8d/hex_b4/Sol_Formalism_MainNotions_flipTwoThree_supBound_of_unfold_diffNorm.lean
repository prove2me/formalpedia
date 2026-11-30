-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.supBound_of_unfold_diffNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:59.223129+00:00
-- url     : https://prove2.me/submissions/98e0e408-e2ca-4b6a-a779-af939cfd6cdb

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ad.hex_0a.Thm_Formalism_MainNotions_flipTwoThree_b_latsum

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
theorem _root_.solution (D : D7) (hU : SupUnfold D) (hD : DiffNorm D) : ThetaSupremumBound D := by
  intro i s T Th hA z
  have h2 : (0 : ℝ) < 2 ^ gDim D i := by positivity
  have h := hU i s T Th hA ((4 ^ gDim D i * (2 + 8 * (gDim D i : ℝ) * D.host.v) ^ gDim D i) / 2 ^ gDim D i)
    (fun u => ⟨(b_latsum D hD i s T u).1, by
      rw [le_div_iff₀ h2, mul_comm]; exact (b_latsum D hD i s T u).2⟩) z
  rw [mul_div_cancel₀ _ h2.ne'] at h
  exact h
end Formalism.MainNotions.flipTwoThree
