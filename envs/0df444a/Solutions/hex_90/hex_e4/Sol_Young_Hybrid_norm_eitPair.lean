-- Prove2me | solution 1 for Young.Hybrid.norm_eitPair
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:47.515527+00:00
-- url     : https://prove2.me/submissions/4bc0d9fd-df76-4dd0-adf7-9e4a11b3360d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Lemma T: shifting the height `t`

Translating `t ↦ t + c` multiplies `λ_{χθ,t}(a, b)` by the unimodular `(a/b)^{ic}`, which can be
moved into the coefficients (`famG_add`). Covering `T/2 ≤ |t| ≤ T` by `≤ 2(T/T' + 1)`
translates of `[T'/2, T']` gives

`youngBound_shift_T`: if `Δ_Θ(Q, k, T', N) ≤ D` and `0 < T' ≤ T`, then
`Δ_Θ(Q, k, T, N) ≤ 4 (T/T') D`.

The blueprint uses this to bound `X_eff Δ(R, ℓ, U, M)` with `X_eff < 1` (main-term section, bound
on `S⁽⁰⁾_{∞,2}`) and to move `|τ| ≤ 1` to height `≥ 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid













variable {Θ : ThetaSel}









end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution (c : ℝ) (x : ℕ × ℕ) : ‖eitPair c x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
