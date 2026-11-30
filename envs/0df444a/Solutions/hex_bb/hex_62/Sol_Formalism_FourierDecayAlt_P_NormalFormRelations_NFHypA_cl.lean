-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.NFHypA.cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:08:06.095783+00:00
-- url     : https://prove2.me/submissions/fef14223-b996-4f82-acca-9d8fb344b556

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_db.hex_58.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_comm_cl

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
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
namespace NFHypA
theorem _root_.solution {b : A} (hb : b ∈ B) {y : A} (hy : y ∈ Subring.closure L.fns) : Commute b y :=
  comm_cl L (H.fn b hb) hy
end NFHypA
end Formalism.FourierDecayAlt.P.NormalFormRelations
