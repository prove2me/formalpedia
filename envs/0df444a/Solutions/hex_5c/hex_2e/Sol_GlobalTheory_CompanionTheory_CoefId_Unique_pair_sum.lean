-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:55:49.424985+00:00
-- url     : https://prove2.me/submissions/32677204-3f47-4260-a596-f1fb6aa2f915

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_45.hex_85.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sum_mul_card_fiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (v : Fin n → ℤ) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n) :
    ∑ a, v a * score T a = ∑ p ∈ prs n, (if p ∈ T then v p.1 else v p.2) := by
  have h1 : ∑ a, v a * score T a = ∑ p ∈ T, v p.1 + ∑ p ∈ prs n \ T, v p.2 := by
    simp only [score, mul_add, Finset.sum_add_distrib]
    rw [sum_mul_card_fiber T Prod.fst v, sum_mul_card_fiber (prs n \ T) Prod.snd v]
  have h2 : ∑ p ∈ prs n, (if p ∈ T then v p.1 else v p.2)
      = ∑ p ∈ prs n \ T, (if p ∈ T then v p.1 else v p.2)
        + ∑ p ∈ T, (if p ∈ T then v p.1 else v p.2) := (Finset.sum_sdiff hT).symm
  have h3 : ∑ p ∈ prs n \ T, (if p ∈ T then v p.1 else v p.2) = ∑ p ∈ prs n \ T, v p.2 :=
    Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_sdiff.1 hp).2
  have h4 : ∑ p ∈ T, (if p ∈ T then v p.1 else v p.2) = ∑ p ∈ T, v p.1 :=
    Finset.sum_congr rfl fun p hp => if_pos hp
  rw [h1, h2, h3, h4, add_comm]
end GlobalTheory.CompanionTheory.CoefId.Unique
