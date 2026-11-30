-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.actA_sci
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:25:03.672103+00:00
-- url     : https://prove2.me/submissions/a25e8e45-f237-4755-88e5-953da6b49dd0

import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc
import Theorems.hex_c9.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_star_sc
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (P : M.Par) (l : Fin P.r) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (star (MA.siteA P (MA.DQ P) l).ci) f =
      fun ρ => Ring.inverse (MA.coordQ (TT := P.TT) (M.vcb l)) * f ρ := by
  show MA.actA P (star (MA.sc P (MA.DQ P) _)) f = _
  rw [star_sc, actA_sc]
  rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
