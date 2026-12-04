-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.hM_inLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:05:46.973267+00:00
-- url     : https://prove2.me/submissions/eddcd220-f321-4404-b243-397f1bdffa25

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_f9.hex_90.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hM_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution (hj : j + 1 ≤ r) (s : ℂ) : Q.inLieLev k r 0 (hM k r j hj (Fin.last j) (Fin.last j) s) :=
  ⟨hM_lie hj _ _ s, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
end Formalism.FourierDecayAlt.P.CutHL
