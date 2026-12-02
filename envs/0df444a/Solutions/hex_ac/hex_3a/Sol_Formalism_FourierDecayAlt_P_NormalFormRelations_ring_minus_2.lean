-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.ring_minus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:16.737165+00:00
-- url     : https://prove2.me/submissions/7561c401-ff6f-41df-9b2b-c307efeaf514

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
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : Type} [Ring R] {a l k E x y z : R} (h : a * k = z) (h' : E * a = a * E) :
    a * ((l + E * k) * x + y) = a * (l * x + y) + E * (z * x) := by
  rw [← h, ← mul_assoc E, ← mul_assoc E, h']; noncomm_ring
end Formalism.FourierDecayAlt.P.NormalFormRelations
