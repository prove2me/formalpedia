-- Prove2me | solution 1 for GlobalTheory.KZ.BettiB.Add.germ_mul_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:59:26.654822+00:00
-- url     : https://prove2.me/submissions/db9c192a-84b8-4f18-bba4-07b2e6df2a96

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
import Theorems.hex_b0.hex_e3.Thm_GlobalTheory_KZ_BettiB_Add_eventually_ne_zero
import Theorems.hex_b7.hex_f2.Thm_GlobalTheory_KZ_BettiB_hs_codiscrete_neBot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB GlobalTheory.KZ.BettiB.Add
namespace GlobalTheory.KZ.BettiB.Add
theorem _root_.solution {b b' : ℂ → ℂ} (hb : DifferentiableOn ℂ b Hs) (hb' : DifferentiableOn ℂ b' Hs)
    (h : (b : Mero) ≠ 0) (h' : (b' : Mero) ≠ 0) : ((b * b' : ℂ → ℂ) : Mero) ≠ 0 := by
  haveI := hs_codiscrete_neBot
  intro H
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at H
  obtain ⟨z, h1, h2, h3⟩ := ((eventually_ne_zero hb h).and ((eventually_ne_zero hb' h').and H)).exists
  exact mul_ne_zero h1 h2 h3
end GlobalTheory.KZ.BettiB.Add
