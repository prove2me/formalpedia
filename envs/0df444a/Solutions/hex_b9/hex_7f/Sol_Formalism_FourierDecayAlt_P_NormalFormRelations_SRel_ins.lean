-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:09:15.898476+00:00
-- url     : https://prove2.me/submissions/61a55e53-0538-44db-827f-84e21aca0f2f

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_0d.hex_69.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_eU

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
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
variable (R)
variable {R}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
theorem _root_.solution (a : S) {M : M2 (SlopeTestRemainingChoices S A)} {M' : M2 (SlopeTestRemainingChoices S A')} (h : ((R.mat (Ix S)).mat (Fin 2)).r M M') :
    (R.mat (Ix S)).r (Wd.ins a M) (Wd.ins a M') :=
  sum _ fun i _ => sum _ fun j _ => (R.mat (Ix S)).mul (eU a i j) (h i j)
end Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
