-- Prove2me | solution 1 for Young.Hybrid.tsupport_omega0
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:33:06.247483+00:00
-- url     : https://prove2.me/submissions/3e5cfe54-8a62-4bb3-98f4-fa95cca7da09

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Mathlib

/-!
# A smooth dyadic partition of unity (blueprint, Prop. 5.5, Step 5)

`ω₀(x) = ρ(x) − ρ(2x)` with `ρ(x) = smoothTransition(2 − x)`, which is `1` for `x ≤ 1` and `0`
for `x ≥ 2`. Then `ω₀` is smooth with `tsupport ω₀ ⊆ [1/2, 2]` (`tsupport_omega0`), and the
dyadic sum telescopes: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J` (`sum_omega0_eq_one`).
In `S_∞` it splits `D = m₁ − m₂` and `m₂` into dyadic ranges `V = 2^j/2` (the paper's `1 < V`
misses `D = 1`; starting at `V = 1/2` fixes it).
-/

open Finset
open scoped ContDiff

namespace Young.Hybrid



















end Young.Hybrid



open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution : tsupport omega0 ⊆ Set.Icc (1 / 2) 2 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra h
  exact hx (omega0_eq_zero fun h' ↦ h (Set.Ioo_subset_Icc_self h'))
