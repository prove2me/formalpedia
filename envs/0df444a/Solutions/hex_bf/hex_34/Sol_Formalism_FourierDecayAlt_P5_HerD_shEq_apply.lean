-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.shEq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:03:34.414382+00:00
-- url     : https://prove2.me/submissions/4f071ae1-ff01-471a-be59-00d8d4faf1fb

import Definitions.hex_c6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianSquareIntegrableAll
import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_1d.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSquareIntegrableOfTransport
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution {r : ℕ} (i : Fin (r + 1)) (c' : Cf (r - i) 0) (l : {l : Fin r // i.val ≤ l.val}) :
    shEq i c' l = c' ((shIdx i).symm l) := by
  unfold shEq
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl
end Formalism.FourierDecayAlt.P5.HerD
