-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.rowsR_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:49.355986+00:00
-- url     : https://prove2.me/submissions/61759b02-0484-4f91-a6dd-6f12616d7c13

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
theorem solution (t : Fin (k + 1)) (j : Fin (r + k)) :
    (rowsR k r t j).val = if j.val < r + t.val then j.val else j.val + 1 := by 
  rfl
