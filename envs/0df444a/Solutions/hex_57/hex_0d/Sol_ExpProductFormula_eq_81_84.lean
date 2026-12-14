-- Prove2me | solution 1 for ExpProductFormula.eq_81_84
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:22.162314+00:00
-- url     : https://prove2.me/submissions/099dff44-51d2-4bae-8b2f-a1f1b0542299

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open ExpProductFormula

theorem solution {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    (∀ X Y : 𝔸,
      ad 𝕜 (X * Y) = lmul 𝕜 X * ad 𝕜 Y + lmul 𝕜 Y * ad 𝕜 X - ad 𝕜 Y * ad 𝕜 X) ∧
    (∀ a b : ℕ → 𝕜, Summable (fun n => a n • A ^ n) → Summable (fun n => b n • A ^ n) →
      ad 𝕜 (powSeries 𝕜 a A * powSeries 𝕜 b A) =
        ad 𝕜 (powSeries 𝕜 b A) * (lmul 𝕜 (powSeries 𝕜 a A) - ad 𝕜 (powSeries 𝕜 a A)) +
          lmul 𝕜 (powSeries 𝕜 b A) * ad 𝕜 (powSeries 𝕜 a A)) ∧
    ∀ b : ℕ → 𝕜, Summable (fun n => b n • A ^ n) →
      ad 𝕜 (A * powSeries 𝕜 b A) =
        ad 𝕜 (powSeries 𝕜 b A) * (lmul 𝕜 A - ad 𝕜 A) + lmul 𝕜 (powSeries 𝕜 b A) * ad 𝕜 A := by
  have product (X Y : 𝔸) (h : Commute X Y) :
      ad 𝕜 (X * Y) = ad 𝕜 Y * (lmul 𝕜 X - ad 𝕜 X) + lmul 𝕜 Y * ad 𝕜 X := by
    rw [show lmul 𝕜 X - ad 𝕜 X = rmul 𝕜 X from sub_sub_cancel _ _]
    ext D
    change X * Y * D - D * (X * Y) = Y * (D * X) - D * X * Y + Y * (X * D - D * X)
    rw [← mul_assoc D X Y, h.eq, mul_sub, ← mul_assoc Y X D]
    abel
  have comm (b : ℕ → 𝕜) : Commute A (powSeries 𝕜 b A) := by
    unfold powSeries
    exact Commute.tsum_right A fun n => ((Commute.refl A).pow_right n).smul_right _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    ext D
    simp [ad, lmul, rmul]
    noncomm_ring
  · intro a b _ _
    apply product
    unfold powSeries
    exact Commute.tsum_left _ fun n => ((comm b).pow_left n).smul_left _
  · intro b _
    exact product _ _ (comm b)
