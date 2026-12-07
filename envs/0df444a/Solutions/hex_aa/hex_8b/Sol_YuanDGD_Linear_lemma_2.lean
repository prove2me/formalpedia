-- Prove2me | solution 1 for YuanDGD.Linear.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T16:12:50.083332+00:00
-- url     : https://prove2.me/submissions/02f11386-3e8e-479c-b624-c786e11d65b8

import Mathlib
import Definitions.hex_31.hex_43.Def_YuanDGD_Linear_Setting
import Theorems.hex_8a.hex_b0.Thm_YuanDGD_Sublinear_lemma_2
open scoped InnerProductSpace
open Matrix
open YuanDGD.Linear

theorem solution {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E p → ℝ)
    (Lf : Fin n → ℝ) (hn : 2 ≤ n) (hsymm : Wᵀ = W) (hds : W ∈ doublyStochastic ℝ (Fin n))
    (hβ : beta W < 1) (hLf : ∀ i, 0 < Lf i)
    (hlip : ∀ i a b, ‖gradient (f i) a - gradient (f i) b‖ ≤ Lf i * ‖a - b‖)
    (α : ℝ) (hα : 0 < α) (B : ℝ) (hB : ∀ s : ℕ, ‖hvec f (dgd W f α) s‖ ≤ B) :
    (∀ (k : ℕ) (i : Fin n),
        ‖gradient (f i) (dgd W f α k i) - gradient (f i) (xbar (dgd W f α) k)‖ ≤
          α * B * Lf i / (1 - beta W)) ∧
      ∀ k : ℕ, ‖gk f (dgd W f α) k - gbar f (dgd W f α) k‖ ≤ α * B * Lh Lf / (1 - beta W) := by
  exact YuanDGD.Sublinear.lemma_2 W f Lf hn hsymm hds hβ hLf hlip α hα B hB
