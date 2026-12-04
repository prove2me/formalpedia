-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.eT_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:37.469403+00:00
-- url     : https://prove2.me/submissions/0a6986fb-47fc-412b-86d9-7c29e946b97b

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_fc.hex_97.Thm_Formalism_L2_SG_Pf_AllRowsAdd_ES_split
import Theorems.hex_a8.hex_78.Thm_Formalism_L2_SG_Pf_AllRowsAdd_biInv_sum
import Theorems.hex_62.hex_f7.Thm_Formalism_L2_SG_Pf_AllRowsAdd_hat_sum
import Theorems.hex_71.hex_c3.Thm_Formalism_L2_SG_Pf_AllRowsFin_biInv_eT
import Theorems.hex_91.hex_87.Thm_Formalism_L2_SG_Pf_AllRowsFin_hat_inj
import Theorems.hex_6f.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461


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
variable {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS
open Classical
namespace Formalism.L2.SG.Pf.AllRowsAdd
theorem _root_.solution (S : Set (Tup2 D)) :
    eT X S = fun x => ∑ t ∈ (labT (D := D)).filter (· ∈ S), eT X {t} x := by
  refine hat_inj hS (biInv_eT X S) (biInv_sum _ _ fun t => biInv_eT X {t}) fun γ => ?_
  rw [hat_sum, hat_eT' hS, ES_split, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hat_eT' hS]
end Formalism.L2.SG.Pf.AllRowsAdd
