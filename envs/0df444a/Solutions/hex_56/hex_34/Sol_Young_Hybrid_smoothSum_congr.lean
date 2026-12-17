-- Prove2me | solution 1 for Young.Hybrid.smoothSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:21.348636+00:00
-- url     : https://prove2.me/submissions/cfdc8a29-c61e-4e24-b161-ab28e8cd836d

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
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Preliminaries for the assembly of Theorem 1.6

* Lemma T upwards: a bound at height `T' ≥ T` gives one at height `T`, losing a factor `4`.
* For `Y < 1` the small-conductor pieces vanish.
* The smooth sum only sees `α` on pairs coprime to `k`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {Θ : ThetaSel}



/-! ### Vanishing for `Y < 1` -/















/-! ### The smooth sum only sees `α` on pairs coprime to `k` -/

theorem lam1_eq_zero_of_not_coprime {q k : ℕ} (ψ : DirichletCharacter ℂ (q * k)) (t : ℝ)
    {p : ℕ × ℕ} (hp : ¬ Nat.Coprime (p.1 * p.2) k) : lam1 ψ t p = 0 := by
  unfold lam1
  rw [Nat.coprime_mul_iff_left, not_and_or] at hp
  rcases hp with h | h
  · have : ψ p.1 = 0 := by
      refine MulChar.map_nonunit _ fun hu ↦ h ?_
      rw [ZMod.isUnit_iff_coprime] at hu
      exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left q rfl) hu
    rw [this, zero_mul, zero_mul]
  · have : ψ p.2 = 0 := by
      refine MulChar.map_nonunit _ fun hu ↦ h ?_
      rw [ZMod.isUnit_iff_coprime] at hu
      exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left q rfl) hu
    rw [this, _root_.map_zero, mul_zero, zero_mul]



end Young.Hybrid



open Finset Complex MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem solution (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) {α α' : ℕ × ℕ → ℂ}
    (h : ∀ p ∈ pairs N, Nat.Coprime (p.1 * p.2) k → α p = α' p) :
    smoothSum w Q k T N α = smoothSum w Q k T N α' := by
  unfold smoothSum smoothG
  congr 1
  funext t
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine sum_congr rfl fun ψ _ ↦ ?_
  congr 3
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hc : Nat.Coprime (p.1 * p.2) k
  · rw [h p hp hc]
  · rw [lam1_eq_zero_of_not_coprime ψ t hc, mul_zero, mul_zero]
