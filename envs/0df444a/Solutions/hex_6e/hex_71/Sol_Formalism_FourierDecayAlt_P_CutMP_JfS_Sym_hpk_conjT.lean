-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_conjT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:36.484248+00:00
-- url     : https://prove2.me/submissions/9af3182a-0d19-41c3-b90b-de85ca183787

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_37.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_conjT
import Theorems.hex_3c.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_CB_hpk_conjT
import Theorems.hex_14.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_h

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
theorem solution : (Hpk k r)ᴴ = Hpk k r := by
  exact Formalism.FourierDecayAlt.P.Qx2.hpk_h
