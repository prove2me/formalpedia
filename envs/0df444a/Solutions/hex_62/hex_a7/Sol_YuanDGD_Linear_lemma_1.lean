-- Prove2me | solution 1 for YuanDGD.Linear.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T16:27:58.619152+00:00
-- url     : https://prove2.me/submissions/8359da09-9da1-4aa2-a9f1-b4a01c7ad20e

import Mathlib
import Definitions.hex_31.hex_43.Def_YuanDGD_Linear_Setting
import Theorems.hex_21.hex_98.Thm_YuanDGD_Sublinear_lemma_1
open scoped InnerProductSpace
open Matrix
open YuanDGD.Linear

theorem solution {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E p → ℝ)
    (hn : 2 ≤ n) (hsymm : Wᵀ = W) (hds : W ∈ doublyStochastic ℝ (Fin n))
    (hβ : beta W < 1) (α : ℝ) (hα : 0 < α) (B : ℝ)
    (hB : ∀ s : ℕ, ‖hvec f (dgd W f α) s‖ ≤ B) :
    ∀ (k : ℕ) (i : Fin n), ‖dgd W f α k i - xbar (dgd W f α) k‖ ≤ α * B / (1 - beta W) := by
  exact YuanDGD.Sublinear.lemma_1 W f hn hsymm hds hβ α hα B hB
