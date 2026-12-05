-- Prove2me | solution 1 for GlobalTheory.PairLift.FromSigned.sub_mem_blockList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:27.349099+00:00
-- url     : https://prove2.me/submissions/93967f59-bb2c-4688-a1ce-e1d4e75ffb87

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
import Theorems.hex_77.hex_cd.Thm_GlobalTheory_PairLift_FromSigned_mem_blockList
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
theorem _root_.solution {t : ℕ} {y c' : ℚ} : y - c' ∈ Formalism.BasicNotions.TH.block t ↔ y ∈ TPar.block c' t := by
  rw [mem_blockList, GlobalTheory.SignedHC.mem_block]
  exact exists_congr fun a => and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩
end GlobalTheory.PairLift.FromSigned
