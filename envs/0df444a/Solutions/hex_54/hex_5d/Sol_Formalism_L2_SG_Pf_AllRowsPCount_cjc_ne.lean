-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.cjc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:56:47.068314+00:00
-- url     : https://prove2.me/submissions/6b51146d-258a-410b-b2cb-b6cafcbdc2df

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_ba.hex_f5.Thm_Formalism_L2_SG_Pf_AllRowsKpp_cJ_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution : cjc (D := D) p ≠ 0 := by
  unfold cjc
  refine Finset.prod_ne_zero_iff.2 fun kv _ => ?_
  split_ifs
  · exact inv_ne_zero (Nat.cast_ne_zero.2 (cJ_pos D kv.1).ne')
  · exact one_ne_zero
end Formalism.L2.SG.Pf.AllRowsPCount
