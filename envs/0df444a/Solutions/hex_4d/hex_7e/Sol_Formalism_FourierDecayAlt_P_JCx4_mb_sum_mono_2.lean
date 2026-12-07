-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.JCx4.mb_sum_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:20:36.374992+00:00
-- url     : https://prove2.me/submissions/f7ff19a8-f48e-42f5-9b05-5fd8f399762e

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (F : mbV k r → E) (g : mbV k r) {a b : ℕ} (h : a ≤ b) :
    ∑ l ∈ Finset.range a, ‖iteratedFDeriv ℝ l F g‖ ≤ ∑ l ∈ Finset.range b, ‖iteratedFDeriv ℝ l F g‖ := by 
  first | exact le_rfl | exact bot_le | exact le_top | (intros; gcongr) | simp | simp_all | omega | linarith
