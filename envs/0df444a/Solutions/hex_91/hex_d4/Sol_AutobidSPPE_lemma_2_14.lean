-- Prove2me | solution 1 for AutobidSPPE.lemma_2_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:04.233637+00:00
-- url     : https://prove2.me/submissions/477669a1-a114-4001-abf5-907d4be8d516

import Mathlib
import Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    ∀ k : ℕ, 1 ≤ k → k < n → ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖ := by
  apply AutobidSPPE.lemma_2_14_core <;> assumption
