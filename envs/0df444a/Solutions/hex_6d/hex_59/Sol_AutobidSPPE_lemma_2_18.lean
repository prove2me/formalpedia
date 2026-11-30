-- Prove2me | solution 1 for AutobidSPPE.lemma_2_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:36.40986+00:00
-- url     : https://prove2.me/submissions/4584ecc4-f0ff-43f9-8b32-b30e5ec3d7e1

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) (tie : TieRule n) :
    ∀ α : Fin n → ℝ, (fun i => vbar i * α i) ∈ endpointBox vbar ρ →
      0 ≤ potential vbar vhat ρ α ∧ potential vbar vhat ρ α ≤ 1 ∧
      potential vbar vhat ρ (iterate vbar ρ tie τ α 1) ≤
        theta vhat ρ τ ^ 2 * potential vbar vhat ρ α ∧
      ‖residual vbar ρ tie α‖ ^ 2 ≤ Qres vhat ρ ^ 2 * potential vbar vhat ρ α ∧
      Qres vhat ρ ^ 2 * potential vbar vhat ρ α ≤
        Qres vhat ρ ^ 2 / (1 - theta vhat ρ τ ^ 2) *
          (potential vbar vhat ρ α - potential vbar vhat ρ (iterate vbar ρ tie τ α 1)) := by
  apply AutobidSPPE.lemma_2_18_core <;> assumption
