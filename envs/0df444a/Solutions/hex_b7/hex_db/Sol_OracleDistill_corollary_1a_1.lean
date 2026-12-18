-- Prove2me | solution 1 for OracleDistill.corollary_1a_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:26:50.732204+00:00
-- url     : https://prove2.me/submissions/25d75d33-de65-4a7f-96d6-82154e63b732

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_49.hex_13.Thm_OracleDistill_theorem_1a
import Theorems.hex_cf.hex_a8.Thm_OracleDistill_theorem_6

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace W42A

theorem main1a1 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → ∀ ϵ : ℝ, 0 < ϵ →
      ∀ Rec : Superop (QI n (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) × Bits n) (Bits n),
        IsChannel Rec →
        RecoveryIdentity (c3Seed n α ξ) (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) (Nat.floor (α * n)) Rec →
        ∀ E : (Bits n → Bits m) → Superop (Bits n) (Bits n),
          (∀ f, IsWeightNoise (Nat.floor (α * n / 2)) (E f)) →
          ∀ f : Bits n → Bits m,
            dnorm (twoStageAdv (c3Seed n α ξ) (Nat.ceil (2 / ξ n *
              (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (4 / ϵ))) 1 Rec
                (idxNoisyOracle (E f) f) - boolOracle f) ≤ ϵ := by
  obtain ⟨n₀, h6⟩ := theorem_6 α hα0 hα1 ξ hξ
  refine ⟨max n₀ 1, fun n hn m hm ϵ hϵ => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨-, hEOC, hmp⟩ := h6 n hn0
  have hξ1 := hξ.1 n
  have hξ0 : 0 < ξ n := lt_of_lt_of_le one_pos hξ1
  have hη : 0 < matchedPower (c3Seed n α ξ) := by rw [hmp]; positivity
  have hLeq : Nat.ceil (2 / matchedPower (c3Seed n α ξ) * Real.log (4 / ϵ)) =
      Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (4 / ϵ)) := by
    congr 1
    rw [hmp, Real.rpow_neg (by norm_num)]
    field_simp
  have hwr : 2 * Nat.floor (α * n / 2) ≤ Nat.floor (α * n) := by
    have h0 : (0 : ℝ) ≤ α * n / 2 := by positivity
    have h1 := Nat.floor_le h0
    apply Nat.le_floor
    push_cast
    linarith
  have key : ∀ L : ℕ, L = Nat.ceil (2 / matchedPower (c3Seed n α ξ) * Real.log (4 / ϵ)) →
      ∀ Rec : Superop (QI n L × Bits n) (Bits n), IsChannel Rec →
        RecoveryIdentity (c3Seed n α ξ) L (Nat.floor (α * n)) Rec →
        ∀ E : (Bits n → Bits m) → Superop (Bits n) (Bits n),
          (∀ f, IsWeightNoise (Nat.floor (α * n / 2)) (E f)) →
          ∀ f : Bits n → Bits m,
            dnorm (twoStageAdv (c3Seed n α ξ) L 1 Rec (idxNoisyOracle (E f) f) - boolOracle f) ≤ ϵ := by
    intro L hL
    subst hL
    intro Rec hRec hRecId E hE f
    exact theorem_1a n m hn1 hm (Nat.floor (α * n / 2)) (Nat.floor (α * n)) hwr (c3Seed n α ξ) hEOC
      hη ϵ hϵ Rec hRec hRecId E hE f
  exact key _ hLeq.symm

end W42A

/-- **Corollary 1a.1** (Distillation under adversarial noise via Construction 3; arXiv:2609.31596v1,
Corollary 1a.1, p. 43). For any `α ∈ (0, 0.16]` and sufficiently large `n`, the two-stage protocol
with the query states of Construction 3 distills the family of weight-`⌊αn/2⌋` noisy Boolean oracles
`Õ^adv_F` into `O_F` with precision `ϵ` and query complexity
`T_OD = 2⌈(2/ξ(n)) · 2^{n(H(α)+2α)} ln(4/ϵ)⌉` (B57), where `ξ(n) ≥ 1` is any function with
`log ξ(n) = o(n)`.
The protocol has `L = ⌈(2/ξ(n)) 2^{n(H(α)+2α)} ln(4/ϵ)⌉` blocks (`T_OD = 2L`), `w* = 1`, any recovery
channel satisfying (B22) for `r = ⌊αn⌋`; `n₀` depends only on `α` and `ξ`; `m ≥ 1`, `ϵ > 0`. -/
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → ∀ ϵ : ℝ, 0 < ϵ →
      ∀ Rec : Superop (QI n (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) × Bits n) (Bits n),
        IsChannel Rec →
        RecoveryIdentity (c3Seed n α ξ) (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) (Nat.floor (α * n)) Rec →
        ∀ E : (Bits n → Bits m) → Superop (Bits n) (Bits n),
          (∀ f, IsWeightNoise (Nat.floor (α * n / 2)) (E f)) →
          ∀ f : Bits n → Bits m,
            dnorm (twoStageAdv (c3Seed n α ξ) (Nat.ceil (2 / ξ n *
              (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (4 / ϵ))) 1 Rec
                (idxNoisyOracle (E f) f) - boolOracle f) ≤ ϵ :=
  W42A.main1a1 α hα0 hα1 ξ hξ
