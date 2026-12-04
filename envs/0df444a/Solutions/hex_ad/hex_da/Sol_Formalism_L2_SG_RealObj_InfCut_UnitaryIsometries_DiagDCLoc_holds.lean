-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.DiagDCLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:31.13462+00:00
-- url     : https://prove2.me/submissions/23516e8a-ee8b-4d7d-8e48-afab65dfb49f

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Theorems.hex_b7.hex_00.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_diagDC_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution : JacobianCoordinates.DiagDCLoc := by
  intro n r k ε e z z' T T' sc hF c hc g g' h1 h2
  obtain ⟨s, s', hs, hs', hg⟩ :=
    diagDC_pair ε sc e z z' T T' hF.ee hF.ez hF.ez' hF.zz hF.zz' c hc.1 hc.2 g g' h1 h2
  exact ⟨s, hs, s', hs', hg⟩
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
