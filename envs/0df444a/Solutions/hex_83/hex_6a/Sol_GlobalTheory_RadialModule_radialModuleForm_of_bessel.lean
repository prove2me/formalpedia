-- Prove2me | solution 1 for GlobalTheory.RadialModule.radialModuleForm_of_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:11:25.64359+00:00
-- url     : https://prove2.me/submissions/8e536f84-62f5-4a56-8808-ff74b8b82d1c

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Theorems.hex_08.hex_df.Thm_GlobalTheory_RadialModule_radialModuleForm_of_xiExists
import Theorems.hex_6a.hex_f3.Thm_GlobalTheory_HCXi_xiExists_of_besselXiIntegrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.RadialModule
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
namespace GlobalTheory.RadialModule
theorem _root_.solution (h : GlobalTheory.HCXi.BesselXiIntegrable) : JC.RadialModuleForm :=
  radialModuleForm_of_xiExists (GlobalTheory.HCXi.xiExists_of_besselXiIntegrable h)
end GlobalTheory.RadialModule
