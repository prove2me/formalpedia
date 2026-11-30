-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.star_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:54:03.340173+00:00
-- url     : https://prove2.me/submissions/63ae6397-fe73-4aab-912b-12b9e7534050

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {Y : ℂ} (h : star Y = Y) : star (Y + 1) = Y + 1 := by rw [star_add, h, star_one]
end Formalism.FourierDecayAlt.P.NormalFormRelations
