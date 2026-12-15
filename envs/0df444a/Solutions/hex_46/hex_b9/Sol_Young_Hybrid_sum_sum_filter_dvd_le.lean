-- Prove2me | solution 1 for Young.Hybrid.sum_sum_filter_dvd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:25.885355+00:00
-- url     : https://prove2.me/submissions/2d84e535-a631-4790-83a6-35800cb362fb

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_f2.Thm_Young_Hybrid_card_primes_dvd_mul_log_le
import Theorems.hex_e5.hex_d8.Thm_Young_Hybrid_mem_moduli
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/













/-! ### Twisting by `ψ` mod `p` -/















/-! ### The argument -/





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

/-- On average over `p ∈ Ps`, the part of a sum over moduli with `p ∣ q` is small. -/
theorem solution {Q P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (Y : ℕ → ℝ) (hY : ∀ q, 0 ≤ Y q) :
    ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q ≤
      Real.log Q / Real.log P * ∑ q ∈ moduli Q k, Y q := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [mul_sum]
  calc ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q
      = ∑ q ∈ moduli Q k, ((Ps.filter (· ∣ q)).card : ℝ) * Y q := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ moduli Q k, Real.log Q / Real.log P * Y q := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hY q)
        obtain ⟨hq1, hqQ, -, -⟩ := mem_moduli hq
        rw [le_div_iff₀ hlogP]
        exact (card_primes_dvd_mul_log_le Ps hprime hP hpP hq1).trans
          (Real.log_le_log (by exact_mod_cast hq1) hqQ)
