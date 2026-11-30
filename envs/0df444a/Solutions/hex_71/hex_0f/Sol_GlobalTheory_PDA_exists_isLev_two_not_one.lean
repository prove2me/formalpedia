-- Prove2me | solution 1 for GlobalTheory.PDA.exists_isLev_two_not_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:07.143546+00:00
-- url     : https://prove2.me/submissions/e5c79085-6db9-4233-b0d1-7127cf687d58

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_7d.hex_d4.Thm_GlobalTheory_PDA_isLev_one_iff_eq_bot
import Theorems.hex_cb.hex_02.Thm_GlobalTheory_PDA_isLev_sqDP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
namespace GlobalTheory.PDA
theorem _root_.solution :
    ∃ δ : DividedPowers (Ideal.span {(2 : ZMod 4)}), IsLev δ 2 ∧ ¬ IsLev δ 1 := by
  have h : Ideal.span {(2 : ZMod 4)} ^ 2 = 0 := by
    rw [Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; decide
  refine ⟨_, isLev_sqDP h, ?_⟩
  rw [isLev_one_iff_eq_bot, Ideal.span_singleton_eq_bot]; decide
end GlobalTheory.PDA
