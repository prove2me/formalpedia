-- Prove2me | solution 1 for GlobalTheory.FockSeq.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:24:57.438498+00:00
-- url     : https://prove2.me/submissions/73407898-b97e-43c7-83bd-a14d7be4e1c4

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Theorems.hex_0a.hex_2e.Thm_GlobalTheory_FockSeq_wt_ne_zero
import Theorems.hex_ec.hex_6b.Thm_GlobalTheory_FockSeq_emb_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]
namespace GlobalTheory.FockSeq
theorem _root_.solution : Function.Injective (emb σ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  ext α
  have h : emb σ f α = 0 := by rw [hf]; rfl
  rw [emb_apply] at h
  rw [coeff_zero]
  exact (mul_eq_zero.1 h).resolve_right (wt_ne_zero α)
end GlobalTheory.FockSeq
