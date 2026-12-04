-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.FormRegularity.zhatO_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:15:22.731663+00:00
-- url     : https://prove2.me/submissions/df230542-622f-4c9b-8fd6-b59d06290e1e

import Mathlib
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_de.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianSumFrames
import Definitions.hex_11.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TraceEqSumPlaces
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.FormRegularity
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames
  Formalism.MainNotions.S.Lat
variable {r : ℕ}
namespace Formalism.L2.SG.RealObj.FormRegularity
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : ZhatO Z = Z * sgn r := by
  ext a b
  rw [ZhatO, sgn, Matrix.mul_diagonal, mul_comm]
end Formalism.L2.SG.RealObj.FormRegularity
