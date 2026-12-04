-- Prove2me | solution 1 for Formalism.L2.S.Pv.TauS.tauU_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:12:08.270533+00:00
-- url     : https://prove2.me/submissions/a079a18f-4f07-48c2-a18a-1c575df5689d

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Theorems.hex_da.hex_2a.Thm_Formalism_L2_S_Pv_TauS_psiInfU_one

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
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.TauS
theorem _root_.solution (u : D.what₂.Word) : Formalism.L2.SG.RealObj.EnergyInst.tauU X u 1 = 1 := by
  unfold Formalism.L2.SG.RealObj.EnergyInst.tauU
  rw [psiInfU_one, (X.piU_rep u).1, one_smul]
end Formalism.L2.S.Pv.TauS
