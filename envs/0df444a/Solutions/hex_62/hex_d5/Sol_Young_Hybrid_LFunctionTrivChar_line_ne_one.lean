-- Prove2me | solution 1 for Young.Hybrid.LFunctionTrivChar_line_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:51.354409+00:00
-- url     : https://prove2.me/submissions/83492918-b68b-4ce5-a6b9-afb56a6a77ff

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The dual factor on the line `Re s = 1 - ε` (Theorem 1.5, stage E2)

On `s = 1 - ε + iy` the numerator-free dual factor `D₀(s)` is jointly continuous in `(y, u)`
(`continuous_dualFac0_joint`) and bounded uniformly in `u` by `C N^{1-ε} q^{2ε-1} (1 + |y|)^3`
(`norm_dualFac0_one_sub_le`).
-/

open Complex MeasureTheory

namespace Young.Hybrid























end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

theorem solution {ε : ℝ} (hε2 : ε < 1 / 2) (y : ℝ) :
    2 * (1 - lineS ε y) ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h
  simp [lineS] at this
  linarith
