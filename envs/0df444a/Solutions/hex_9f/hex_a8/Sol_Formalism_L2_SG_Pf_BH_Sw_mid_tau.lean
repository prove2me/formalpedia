-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.mid_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:03:47.296274+00:00
-- url     : https://prove2.me/submissions/f82826a2-0c40-419b-bcde-ce5521111e43

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_2d.hex_42.Thm_Formalism_L2_SG_Pf_BH_Sw_mid_iff
import Theorems.hex_df.hex_62.Thm_Formalism_FourierDecayAlt_P_B2x2_mid_iff
import Theorems.hex_75.hex_9f.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mid_iff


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
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution (i : Fin (2 * r + k + 1)) : Mid k r (tau k r i) ↔ Mid k r i := by
  rw [mid_iff, mid_iff, dg_tau]; have := dg_le (k := k) (r := r) i; omega
end Formalism.L2.SG.Pf.BH.Sw
