-- Prove2me | solution 1 for GlobalTheory.AdelicLimitCompactness.exists_limit_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:40.433324+00:00
-- url     : https://prove2.me/submissions/4190e126-5d88-4efa-b285-c17b603a5c7d

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
import Theorems.hex_05.hex_98.Thm_GlobalTheory_AdelicLimitCompactness_exists_limit_compact
import Theorems.hex_01.hex_fc.Thm_GlobalTheory_AdelicLimitCompactness_compactSpace_integers
import Theorems.hex_52.hex_c8.Thm_GlobalTheory_AdelicLimitCompactness_eval_ofInt
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_AdelicLimitCompactness_isInt_ofInt
import Theorems.hex_36.hex_19.Thm_GlobalTheory_AdelicLimitCompactness_afp_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}
namespace GlobalTheory.AdelicLimitCompactness
theorem _root_.solution (c : ℕ → ℤ)
    (hc : ∀ n m : ℕ, 0 < n → 0 < m → Nat.Coprime (n * m) p → ∃ z : ℤ, c (n * m) = c n + n * z) :
    ∃ a : AfP p, ∀ n : ℕ, 0 < n → Nat.Coprime n p → ∃ b : AfP p, IsIntAf b ∧ a = (c n : AfP p) + n * b := by
  have h : ∀ v : AwayP p, ∃ a : v.1.adicCompletionIntegers ℚ, ∀ n : ℕ, 0 < n → Nat.Coprime n p →
      ∃ b : v.1.adicCompletionIntegers ℚ, a = (c n : v.1.adicCompletionIntegers ℚ) + n * b := fun v =>
    haveI := compactSpace_integers v.1
    exists_limit_compact p _ c hc
  choose a ha using h
  refine ⟨ofInt a, fun n hn hp => ?_⟩
  choose b hb using fun v => ha v n hn hp
  refine ⟨ofInt b, isInt_ofInt b, afp_ext fun v => ?_⟩
  rw [map_add, map_mul, map_intCast, map_natCast, eval_ofInt, eval_ofInt, hb v]
  push_cast
  rfl
end GlobalTheory.AdelicLimitCompactness
