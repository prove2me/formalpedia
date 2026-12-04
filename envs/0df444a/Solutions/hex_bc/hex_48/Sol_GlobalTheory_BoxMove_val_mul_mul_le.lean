-- Prove2me | solution 1 for GlobalTheory.BoxMove.val_mul_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:11.757481+00:00
-- url     : https://prove2.me/submissions/5a6c87da-d56f-40a4-8917-2c682e1ae643

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.BoxMove
namespace GlobalTheory.BoxMove
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] {a b c e : ℕ}
    (P : Matrix (Fin a) (Fin b) k) (M : Matrix (Fin b) (Fin c) k) (Q : Matrix (Fin c) (Fin e) k)
    (γ : ValueGroupWithZero k)
    (hP : ∀ i j, valuation k (P i j) ≤ 1) (hM : ∀ i j, valuation k (M i j) ≤ γ)
    (hQ : ∀ i j, valuation k (Q i j) ≤ 1) :
    ∀ i j, valuation k ((P * M * Q) i j) ≤ γ := by
  have h1 : ∀ i l, valuation k ((P * M) i l) ≤ γ := by
    intro i l
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul]
    calc valuation k (P i m) * valuation k (M m l) ≤ 1 * γ :=
          mul_le_mul' (hP i m) (hM m l)
      _ = γ := one_mul _
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  calc valuation k ((P * M) i l) * valuation k (Q l j) ≤ γ * 1 :=
        mul_le_mul' (h1 i l) (hQ l j)
    _ = γ := mul_one _
end GlobalTheory.BoxMove
