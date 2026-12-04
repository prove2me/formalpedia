-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.star_sq2_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:44:17.621006+00:00
-- url     : https://prove2.me/submissions/f308b365-8342-4f5d-9ae0-921e1af08b0a

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_8e.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXUni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : star sq2 = sq2 := by
  unfold sq2; rw [Complex.star_def, Complex.conj_ofReal]
end Formalism.L2.SG.Pf.NcReal.JX
