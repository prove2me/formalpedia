-- Prove2me | solution 2 for GlobalTheory.JSW.MirCinf.sandCLMInf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:23.088596+00:00
-- url     : https://prove2.me/submissions/6a26beac-4a2b-48d7-81c1-d81a6c30ab04

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW
open scoped FourierTransform
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution (A B : Matrix (Fin n) (Fin n) (Cinf E)) (x : Fin n → Fin n → Cinf E) (i j : Fin n) :
    sandCLMInf A B x i j = (A * Matrix.of x * B) i j := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
