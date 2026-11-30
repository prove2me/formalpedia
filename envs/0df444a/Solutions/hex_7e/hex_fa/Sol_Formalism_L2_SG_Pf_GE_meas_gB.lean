-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GE.meas_gB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:25.608053+00:00
-- url     : https://prove2.me/submissions/2b5430be-6024-4e0d-8bcf-f9b2d73f8188

import Mathlib
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_4e.hex_54.Thm_Formalism_L2_SG_Pf_Jac_meas_PQinv
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GE
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.WB Formalism.L2.SG.Pf.Jac
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.GE
theorem _root_.solution (E : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) {f : Mt k r → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : Mt k r × Mt k r => f (gB E p.1 p.2) :=
  hf.comp (meas_PQinv (fun p : Mt k r × Mt k r => Matrix.of p.1 * E) (fun p => Matrix.of p.2) (by fun_prop) (by fun_prop))
end Formalism.L2.SG.Pf.GE
