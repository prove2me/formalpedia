-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.pairing_even_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:08.68965+00:00
-- url     : https://prove2.me/submissions/953b20ed-6e02-42ff-a017-03d76b2ad1fd

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_2a.hex_f4.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_eval_idFrame_rowAct
import Theorems.hex_c4.hex_8d.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_hvE_eq
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_2c.hex_ff.Thm_Formalism_L2_G_Model_TS_Top_fockRRowAct
import Theorems.hex_74.hex_43.Thm_Formalism_L2_G_Model_TS_Top_fock_pairing_highest_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open BidetPairing
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : PairE := by
  intro K _ _ n ν hν c hc x Q hQ
  rw [hvE_eq K n ν hν c hc x, Top.fockRRowAct,
    Top.fock_pairing_highest_weight K n n le_rfl ν hν _ (dualWeylRowStable K n n ν _ Q hQ), eval_idFrame_rowAct]
  rfl
end Formalism.L2.PairingIndexBounds.Ent
