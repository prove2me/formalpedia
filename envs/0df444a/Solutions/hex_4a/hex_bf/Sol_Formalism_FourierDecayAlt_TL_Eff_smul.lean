-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.Eff.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:03:20.887054+00:00
-- url     : https://prove2.me/submissions/63fc9c7d-1095-4ffc-9c4b-d9b4fd151b01

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
namespace Eff
theorem _root_.solution {L : LevelData A r} {φ : A →+* A} {t t' : ℂ} (h : Eff L φ t t') (z : ℂ) (x : A) :
    φ (z • x) = z • φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, h.al]
end Eff
end Formalism.FourierDecayAlt.TL
