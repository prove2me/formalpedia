-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.RealPhaseFrames.sgLoF_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:51.146658+00:00
-- url     : https://prove2.me/submissions/660cb03b-d3b8-4707-96e4-d5390e1091ff

import Mathlib
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
import Definitions.hex_75.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
import Theorems.hex_8f.hex_06.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgLoF_eq
import Theorems.hex_ed.hex_75.Thm_Formalism_L2_SG_RealObj_FormRegularity_sgLo_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RealPhaseFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames Formalism.L2.SG.Pf.PointMatrixPhases
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.RealPhaseFrames
theorem _root_.solution (L : Formalism.L2.SG.PairVal.MatR D) (ψ : D.host.E →+* ℂ) :
    sgLoF (L.map ψ) = ψ (Formalism.L2.SG.PairVal.sgLo L) := by
  rw [sgLoF_eq, FormRegularity.sgLo_eq, map_sum]
  rfl
end Formalism.L2.SG.RealObj.RealPhaseFrames
