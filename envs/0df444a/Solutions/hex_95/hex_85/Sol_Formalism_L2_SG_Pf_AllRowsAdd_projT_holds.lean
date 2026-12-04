-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.projT_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:59:13.069497+00:00
-- url     : https://prove2.me/submissions/5316e3b9-b55c-4e0f-b489-b62760ca0d5f

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_f4.hex_74.Thm_Formalism_L2_SG_Pf_AllRowsAdd_egA_conv_eT
import Theorems.hex_85.hex_cf.Thm_Formalism_L2_SG_Pf_AllRowsAdd_etConv_holds
import Theorems.hex_3b.hex_a0.Thm_Formalism_L2_SG_Pf_AllRowsAdd_etSA_holds
import Theorems.hex_29.hex_02.Thm_Formalism_L2_SG_Pf_RowsGoodRed_etAdj_of
import Theorems.hex_e3.hex_93.Thm_Formalism_L2_SG_Pf_RowsGoodRed_etEmpty
import Theorems.hex_0b.hex_0a.Thm_Formalism_L2_SG_Pf_RowsGoodRed_etGood_of
import Theorems.hex_75.hex_e5.Thm_Formalism_L2_SG_Pf_RowsGoodRed_projT_of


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
theorem _root_.solution (G : Formalism.L2.SG.RowDict.GoodOp X) : Formalism.L2.SG.Pf.RowsGoodRed.ProjT X G :=
  Formalism.L2.SG.Pf.RowsGoodRed.projT_of X G (etConv_holds X) (Formalism.L2.SG.Pf.RowsGoodRed.etEmpty X)
    (Formalism.L2.SG.Pf.RowsGoodRed.etAdj_of X (etSA_holds X)) (Formalism.L2.SG.Pf.RowsGoodRed.etGood_of X G (egA_conv_eT X))
end Formalism.L2.SG.Pf.AllRowsAdd
