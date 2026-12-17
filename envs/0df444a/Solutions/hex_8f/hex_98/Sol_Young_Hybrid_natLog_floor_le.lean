-- Prove2me | solution 1 for Young.Hybrid.natLog_floor_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:04.325364+00:00
-- url     : https://prove2.me/submissions/0bf7b874-397c-4054-ae26-d698b8495778

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_c1.hex_04.Def_Young_Hybrid_Thm16Final
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

















/-! ### Theorem 1.6 -/



/-! ### The bootstrap with `Theorem16''` -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- `log₂ N + 1 ≪_η N^η`. -/
theorem solution {N η : ℝ} (hN : 1 ≤ N) (hη : 0 < η) :
    ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / η + 1) * N ^ η := by
  set L := Nat.log 2 ⌊N⌋₊ with hLdef
  have hf : ⌊N⌋₊ ≠ 0 := by have := Nat.floor_pos.mpr hN; omega
  have h2L : (2 : ℝ) ^ L ≤ N := by
    have := Nat.pow_log_le_self 2 hf
    calc (2 : ℝ) ^ L = ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ⌊N⌋₊ := by exact_mod_cast this
      _ ≤ N := Nat.floor_le (by linarith)
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2L
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : Real.log N ≤ N ^ η / η := Real.log_le_rpow_div (by linarith) hη
  have hNη : 1 ≤ N ^ η := Real.one_le_rpow hN hη.le
  have h0 : (0 : ℝ) ≤ L := by positivity
  have hL : (L : ℝ) ≤ 2 / η * N ^ η := by
    have h1 : (L : ℝ) * (1 / 2) ≤ (L : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le h0
    have h2 : N ^ η / η * 2 = 2 / η * N ^ η := by ring
    linarith
  push_cast
  rw [add_mul, one_mul]
  linarith
