-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.mul_io_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:45:42.991063+00:00
-- url     : https://prove2.me/submissions/ff138775-5a1c-429c-9978-a14117a7d449

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
omit [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (x : A) (M : SlopeTestRemainingChoices S A) (i j : Ix S) : (M * (io x : SlopeTestRemainingChoices S A)) i j = M i j * x := by
  simp only [io, Matrix.scalar_apply, Matrix.mul_diagonal]
end Formalism.FourierDecayAlt.P.NormalFormRelations
