-- Prove2me | solution 1 for Young.Hybrid.continuous_lam1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:05.785117+00:00
-- url     : https://prove2.me/submissions/5bb9960f-277b-457a-af47-4910b949bef4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Young's norm `Δ₂` (5.8)

`Δ₂(Q, k, T, N)` sums over all `Q/2 < q ≤ Q` (no condition `(q, k) = 1`) and the primitive
characters `ψ` mod `qk`:

`Δ₂ = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑_{Q/2 < q ≤ Q} ∑*_{ψ mod qk} |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`.

For `(q, k) = 1` the map `(χ, θ) ↦ χθ` sends pairs of primitive characters mod `q` and mod `k`
injectively to primitive characters mod `qk`, so `Δ_prim ≤ Δ₂` (`youngBound_prim_of_two`).
With `Reduction.lean`, Theorem 1.6 for `Δ₂` is what Young's Section 5 proves.
-/

open Finset MeasureTheory

namespace Young.Hybrid

























end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution {m : ℕ} (ψ : DirichletCharacter ℂ m) (p : ℕ × ℕ) :
    Continuous fun t ↦ lam1 ψ t p := by
  unfold lam1; fun_prop
