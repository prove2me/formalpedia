-- Prove2me | solution 1 for GlobalTheory.JointHarm.mem_harm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:37.00275+00:00
-- url     : https://prove2.me/submissions/c6d68430-73ea-4dba-94c9-b101fbb18b9f

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_JointHarm_lowering_iff
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_3a.hex_cc.Thm_GlobalTheory_JointHarm_minusPart_fockAct1_offDiagonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
namespace GlobalTheory.JointHarm
theorem _root_.solution (P : Pol p q r s) : (∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) P = 0) ↔
    P ∈ harmSub (zA Prod.swap) (zB Prod.swap) ⊓ harmSub (zC Prod.swap) (zD Prod.swap) := by
  rw [← lowering_iff]
  exact forall₂_congr fun Z hZ => by rw [minusPart_fockAct1_offDiagonal hZ]; rfl
end GlobalTheory.JointHarm
