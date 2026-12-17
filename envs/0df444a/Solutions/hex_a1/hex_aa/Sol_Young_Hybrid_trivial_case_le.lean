-- Prove2me | solution 1 for Young.Hybrid.trivial_case_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:04.972375+00:00
-- url     : https://prove2.me/submissions/a77385d5-3773-44c4-9904-2eb02137ec14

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
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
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

/-- The trivial bound when `QkTN` is bounded. -/
theorem solution {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    {ε K : ℝ} (hε : 0 < ε) (hZ : (Q * k * T * N) ^ (ε / 2) ≤ K) :
    6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N) ≤
      49600 * K ^ (10 / ε) := by
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Z := Q * k * T * N with hZdef
  have hlN : 1 + Real.log N ≤ 2 * Z := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N); linarith
  have hlT : 1 + Real.log T ≤ 2 * Z := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T); linarith
  have hlN0 : 0 ≤ 1 + Real.log N := by have := Real.log_nonneg hN; linarith
  have hlT0 : 0 ≤ 1 + Real.log T := by have := Real.log_nonneg hT; linarith
  have hsq : Real.sqrt N ≤ Z := by
    have : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hQkT : Q * k * T ≤ Z := by
    rw [hZdef]; exact le_mul_of_one_le_right (by positivity) hN
  have hA : Q ^ 2 * k * T ≤ Z * Z := by
    have : Q ^ 2 * k * T = Q * (Q * k * T) := by ring
    rw [this]; exact mul_le_mul hQZ hQkT (by positivity) (by linarith)
  have hB : Q ^ 2 * k * T * Real.sqrt N + N ≤ 2 * Z ^ 3 := by
    have h1 : Q ^ 2 * k * T * Real.sqrt N ≤ Z * Z * Z :=
      mul_le_mul hA hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : Z ≤ Z * Z * Z := by
      have : 1 ≤ Z * Z := one_le_mul_of_one_le_of_one_le hZ1 hZ1
      nlinarith
    have : Z * Z * Z = Z ^ 3 := by ring
    linarith
  have h5 : Z ^ 5 ≤ K ^ (10 / ε) := by
    have : Z ^ 5 = (Z ^ (ε / 2)) ^ (10 / ε) := by
      rw [← Real.rpow_mul (by linarith)]
      have : ε / 2 * (10 / ε) = ((5 : ℕ) : ℝ) := by field_simp; norm_num
      rw [this, Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hZ (by positivity)
  calc 6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)
      ≤ 6200 * (2 * Z) * (2 * Z) * (2 * Z ^ 3) := by
        gcongr
    _ = 49600 * Z ^ 5 := by ring
    _ ≤ 49600 * K ^ (10 / ε) := by gcongr
