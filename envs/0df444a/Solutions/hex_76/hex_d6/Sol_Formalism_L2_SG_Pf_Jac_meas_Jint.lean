-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.meas_Jint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:54:16.759306+00:00
-- url     : https://prove2.me/submissions/d507c13e-1f8d-43d1-b139-39886eb1d145

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_8d.hex_41.Thm_Formalism_L2_SG_Pf_Jac_meas_hnxhn
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) (μW μW' : Measure (Mt k r)) [SFinite μW] [SFinite μW'] :
    Measurable fun x : Mt k r => Jint φ μW μW' (Matrix.of x) := by
  have h5 := hφ.comp (meas_hnxhn (k := k) (r := r))
  have h4 := h5.lintegral_prod_right' (ν := N1 k r)
  have h3 := h4.lintegral_prod_right' (ν := N1 k r)
  have h2 := h3.lintegral_prod_right' (ν := μW')
  have h1 := h2.lintegral_prod_right' (ν := μW)
  exact h1
end Formalism.L2.SG.Pf.Jac
