-- Prove2me | solution 1 for GlobalTheory.T.fockCoinvariants_highestWeightCyclic_multiplicityOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:08:13.383776+00:00
-- url     : https://prove2.me/submissions/90cbdbac-9a29-4102-b50f-0acc09e40ca3

import Mathlib
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOne
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_da.hex_4e.Thm_GlobalTheory_HoweR_coinv_cycMod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), CycMod (fockAct2 P Q R S) (coinv P Q R S x) := by
  first | exact @GlobalTheory.HoweR.coinv_cycMod | exact GlobalTheory.HoweR.coinv_cycMod | (intros; apply GlobalTheory.HoweR.coinv_cycMod <;> assumption)
end _root_.GlobalTheory.T
