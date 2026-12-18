-- Prove2me | solution 1 for IncompatRoI.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:01:28.975224+00:00
-- url     : https://prove2.me/submissions/bdda36be-21d7-424c-85ce-db8c9974ef4e

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Theorems.hex_cc.hex_d6.Thm_IncompatRoI_theorem_3

open scoped Matrix ComplexOrder

open IncompatRoI

/-- arXiv:2605.11924v3, **Corollary 1**: Theorem 3 with `K = E`, where `ϵ(E, E) = 0`. -/
theorem solution {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] (hd : 2 ≤ Fintype.card A)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E)
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΛE : ChannelPOVMCompatible Λ E) :
    2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      disturbance Λ := by
  have h := IncompatRoI.theorem_3 hd E E hE hE Λ hΛ hΛE
  have h0 : povmError E E = 0 := by
    unfold povmError
    simp [opNorm]
  linarith
