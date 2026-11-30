-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.aeval_xn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:37.575142+00:00
-- url     : https://prove2.me/submissions/f99fcec9-7219-4a86-9879-c8f0f54fd41c

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution (n : ℕ) (g : Polynomial (O0 p)) :
    aeval (xn p n) g = Ideal.Quotient.mk (towerIdeal p n) (C g) := by
  have : aeval (xn p n) g =
      ((Ideal.Quotient.mkₐ (O0 p) (towerIdeal p n)).comp (CAlgHom (R := O0 p))) (aeval X g) := by
    rw [← aeval_algHom_apply]; rfl
  rw [this, aeval_X_left_apply]; rfl
end GlobalTheory.K5.OnDVR
