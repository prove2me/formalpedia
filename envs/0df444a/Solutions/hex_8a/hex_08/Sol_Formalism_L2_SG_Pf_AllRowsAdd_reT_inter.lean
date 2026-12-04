-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.reT_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:05:21.711023+00:00
-- url     : https://prove2.me/submissions/c8ce696b-ad32-4ff5-8250-91ea5c00cab5

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_3a.hex_69.Thm_Formalism_L2_SG_Pf_AllRowsAdd_eT_inter
import Theorems.hex_99.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsAdd_hS_X
import Theorems.hex_8d.hex_83.Thm_Formalism_L2_SG_Pf_AllRowsRMul_isRConvF_conv
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsAdd
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsAdd
theorem _root_.solution (S S' : Set (Tup2 D)) : (ReT X S).comp (ReT X S') = ReT X (S ∩ S') := by
  have h := Formalism.L2.SG.Pf.AllRowsRMul.isRConvF_conv X (reT_spec X (etInt_holds X) S) (reT_spec X (etInt_holds X) S')
  rw [eT_inter (hS_X X) S S'] at h
  exact isRConvF_unique X h (reT_spec X (etInt_holds X) (S ∩ S'))
end Formalism.L2.SG.Pf.AllRowsAdd
