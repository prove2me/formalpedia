-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.V_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:11:44.840025+00:00
-- url     : https://prove2.me/submissions/8cedcd6d-01e4-42fc-bafa-457f29240167

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_b6.hex_1b.Thm_Formalism_L2_SG_Pf_AllRowsFin_g_pos
import Theorems.hex_b4.hex_a9.Thm_Formalism_L2_SG_Pf_AllRowsFin_Kg_fin
import Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_one_mem_Kg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution : 0 < V X := by
  have hpos : 0 < X.B.μf (X.B.I.Kg X.B.g) :=
    (X.B.I.topf_open X.B.g (g_pos X)).measure_pos X.B.μf ⟨1, Formalism.L2.SG.AllRowsOf.one_mem_Kg X⟩
  exact ENNReal.toReal_pos hpos.ne' (Kg_fin X).ne
end Formalism.L2.SG.Pf.AllRowsFin
