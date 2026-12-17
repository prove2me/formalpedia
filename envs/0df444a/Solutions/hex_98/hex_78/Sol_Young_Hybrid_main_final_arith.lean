-- Prove2me | solution 1 for Young.Hybrid.main_final_arith
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:45:44.322217+00:00
-- url     : https://prove2.me/submissions/8e989da7-f537-4ab0-998a-1cd5a7e09e92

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

/-- The arithmetic of the main case. -/
theorem solution {C₀ c L2 P P' E F R A A' N D : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    (hL2 : L2 ≤ c * E) (hP' : P' ≤ 4 ^ 20 * P) (hP'0 : 0 ≤ P') (hP1 : 1 ≤ P)
    (hR : R ≤ 1) (hR0 : 0 ≤ R) (hEP : E * P ≤ F) (hA' : A' ≤ 4 * A) (hA'0 : 0 ≤ A')
    (hA : 1 ≤ A) (hN : 0 < N) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    4 * (C₀ * L2 * (P' * (A' + A' / N * D) + R)) ≤
      4 * C₀ * c * (4 ^ 21 + 1) * F * (A + A / N * D) := by
  set S := A + A / N * D with hS
  have hAND : 0 ≤ A / N * D := by have : 0 ≤ A := by linarith
                                  positivity
  have hAS : A ≤ S := by linarith
  have h1 : A' + A' / N * D ≤ 4 * S := by
    have h2 : A' / N * D ≤ 4 * A / N * D := by gcongr
    have h3 : 4 * A / N * D = 4 * (A / N * D) := by ring
    linarith
  have hS0 : 0 ≤ S := by linarith
  have h2 : P' * (A' + A' / N * D) ≤ 4 ^ 20 * P * (4 * S) :=
    mul_le_mul hP' h1 (by positivity) (by positivity)
  have hPS : 1 ≤ P * S := one_le_mul_of_one_le_of_one_le hP1 (hA.trans hAS)
  have h3 : P' * (A' + A' / N * D) + R ≤ (4 ^ 21 + 1) * P * S := by
    have e1 : (4 : ℝ) ^ 20 * P * (4 * S) = 4 ^ 21 * (P * S) := by ring
    have e2 : ((4 : ℝ) ^ 21 + 1) * P * S = 4 ^ 21 * (P * S) + P * S := by ring
    linarith
  have h4 : L2 * (P' * (A' + A' / N * D) + R) ≤ c * E * ((4 ^ 21 + 1) * P * S) :=
    mul_le_mul hL2 h3 (by positivity) (by positivity)
  have h5 : c * E * ((4 ^ 21 + 1) * P * S) ≤ c * (4 ^ 21 + 1) * F * S := by
    have : c * E * ((4 ^ 21 + 1) * P * S) = c * (4 ^ 21 + 1) * (E * P) * S := by ring
    rw [this]; gcongr
  calc 4 * (C₀ * L2 * (P' * (A' + A' / N * D) + R))
      = 4 * C₀ * (L2 * (P' * (A' + A' / N * D) + R)) := by ring
    _ ≤ 4 * C₀ * (c * (4 ^ 21 + 1) * F * S) := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    _ = 4 * C₀ * c * (4 ^ 21 + 1) * F * S := by ring
