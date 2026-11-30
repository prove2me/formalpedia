-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WordCorrespondence.brel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:22:31.002513+00:00
-- url     : https://prove2.me/submissions/4e27e108-94b1-4d6f-91d6-59d9beb9de6a

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_90.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ArelStar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordCorrespondence
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBH
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.WordCorrespondence
theorem _root_.solution {a b c d : SlopeTestRemainingChoices S (Pr V)} {a' b' c' d' : SlopeTestRemainingChoices S (Pr V')} (h1 : ARel T a a') (h2 : ARel T b b')
    (h3 : ARel T c c') (h4 : ARel T d d') : BRel T !![a, b; c, d] !![a', b'; c', d'] := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4
end Formalism.FourierDecayAlt.P.WordCorrespondence
