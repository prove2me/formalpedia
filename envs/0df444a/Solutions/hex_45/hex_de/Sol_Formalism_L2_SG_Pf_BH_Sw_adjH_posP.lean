-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.adjH_posP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:23.835583+00:00
-- url     : https://prove2.me/submissions/457926d7-3b96-4d8f-b861-626b85d71e07

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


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
theorem _root_.solution (Y : Mat k r) : adjH (posP Y) = posP (adjH Y) := by
  ext i j
  rw [adjH_apply]
  unfold posP
  have hi := dg_le (k := k) (r := r) i; have hj := dg_le (k := k) (r := r) j
  by_cases h : dg k r i < dg k r j
  · rw [if_pos (by rw [dg_tau, dg_tau]; omega), if_pos h, adjH_apply]
  · rw [if_neg (by rw [dg_tau, dg_tau]; omega), if_neg h, star_zero, mul_zero, zero_mul]
end Formalism.L2.SG.Pf.BH.Sw
