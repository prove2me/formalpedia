-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.rowsR_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:54:11.558671+00:00
-- url     : https://prove2.me/submissions/9391f749-b37b-46a4-9476-c91c5e9158fa

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
import Theorems.hex_bc.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_rowsR_val
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
namespace Formalism.FourierDecayAlt.P.CutMP.JDBeta
theorem _root_.solution (t : Fin (k + 1)) : StrictMono (rowsR k r t) := by
  intro j₁ j₂ h
  rw [Fin.lt_def, rowsR_val, rowsR_val]
  rw [Fin.lt_def] at h
  split_ifs <;> omega
end Formalism.FourierDecayAlt.P.CutMP.JDBeta
