-- Prove2me | solution 1 for Young.Hybrid.natMul_cpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:20.028213+00:00
-- url     : https://prove2.me/submissions/14f2a9fe-7388-4b40-9f8b-96c7ee0461f5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Factoring out the gcd in the dual sum (Theorem 1.5, stage E)

Writing `(m, n) = (g a, g b)` with `gcd(a, b) = 1`,
`L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (ab)^{-w}`,
since `χ(g) \bar χ(g) = 1_{(g, M) = 1}`. The pole of `L(2w, χ₀)` at `w = 1/2` produces the
dual polar term that matches the elementary main term.
-/

open Complex

namespace Young.Hybrid





























end Young.Hybrid



open Complex
open Young
open Young.Hybrid

theorem solution (a b : ℕ) (s : ℂ) : (((a * b : ℕ) : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  rw [Nat.cast_mul, natCast_mul_natCast_cpow]
