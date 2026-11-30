-- Prove2me | solution 1 for GRH.centered_power_bound_iff_summability_of_its_logarithmic_moments
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:57:21.177911+00:00
-- url     : https://prove2.me/submissions/2ad6b7f0-a265-4372-b4e8-4cd7c9ba0c78

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogMoments

private noncomputable def x (n : ℕ) : ℝ := (n:ℝ)+1
private theorem xpos (n : ℕ) : 0 < x n := by dsimp [x];positivity
private theorem logpos (n : ℕ) : 0 ≤ Real.log (x n) := Real.log_nonneg (by simp [x])
private noncomputable def b (q : ℕ) [NeZero q] (a : ZMod q) (n : ℕ) : ℝ :=
  |GRH.centeredMoebiusBilinear q a n| / x n
private theorem bpos (q : ℕ) [NeZero q] (a : ZMod q) (n : ℕ) : 0 ≤ b q a n :=
  div_nonneg (abs_nonneg _) (xpos n).le

private theorem envelope {q : ℕ} [NeZero q] {a : ZMod q} (t C : ℝ) :
    (∀ n : ℕ, |GRH.centeredMoebiusBilinear q a n| ≤ C * (x n)^(1-t)) ↔
    ∀ n : ℕ, b q a n * Real.exp (t * Real.log (x n)) ≤ C := by
  have eq (n : ℕ) : b q a n * Real.exp (t*Real.log (x n)) =
      |GRH.centeredMoebiusBilinear q a n| / (x n)^(1-t) := by
    rw [Real.rpow_sub (xpos n),Real.rpow_one,Real.rpow_def_of_pos (xpos n),mul_comm (Real.log _) t]
    dsimp [b]
    field_simp [(xpos n).ne',(Real.exp_pos _).ne']
  simp_rw [eq,div_le_iff₀ (Real.rpow_pos_of_pos (xpos _) _)]

private theorem coefficientBound {q : ℕ} [NeZero q] {a : ZMod q} {η C : ℝ}
    (hp : 0<η) (cap : ∀ n, b q a n * Real.exp (η*Real.log (x n)) ≤ C)
    (k n : ℕ) : coefficient q a k n ≤ C*(k.factorial:ℝ)/η^k := by
  apply (le_div_iff₀ (pow_pos hp k)).mpr
  have h := Real.pow_div_factorial_le_exp (η*Real.log (x n)) (mul_nonneg hp.le (logpos n)) k
  have fp : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hh := (div_le_iff₀ fp).mp h
  rw [mul_pow] at hh
  change b q a n*(Real.log (x n))^k*η^k ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hh (bpos q a n),mul_le_mul_of_nonneg_right (cap n) fp.le]

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ σ : ℝ, (1/2:ℝ)<σ → σ<1 →
      ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, |GRH.centeredMoebiusBilinear q a n| ≤ C*((n:ℝ)+1)^σ) ↔
    halfDisk := by
  constructor
  · intro target q _ a ha
    have cap (η : ℝ) (hη : 0<η) (ηh : η<1/2) :
        ∃ C : ℝ, 0≤C ∧ ∀ n, b q a n * Real.exp (η*Real.log (x n)) ≤ C := by
      obtain ⟨C,hC,h⟩ := target q a ha (1-η) (by linarith) (by linarith)
      exact ⟨C,hC,(envelope η C).mp h⟩
    have bounded (k : ℕ) : BddAbove (Set.range (coefficient q a k)) := by
      obtain ⟨C,_,h⟩ := cap (1/4) (by norm_num) (by norm_num)
      exact ⟨_,by rintro _ ⟨n,rfl⟩;exact coefficientBound (by norm_num : (0:ℝ)<1/4) h k n⟩
    refine ⟨bounded,?_⟩
    intro t ht th
    let η := (t+1/2)/2
    have mid : t<η := by dsimp [η];linarith
    have η0 := ht.trans mid
    obtain ⟨C,hC,h⟩ := cap η η0 (by dsimp [η];linarith)
    have major := (summable_geometric_of_lt_one (div_nonneg ht.le η0.le) ((div_lt_one η0).mpr mid)).mul_left C
    apply Summable.of_nonneg_of_le _ _ major
    · intro k
      have z : 0 ≤ moment q a k := by
        apply le_trans _ (le_ciSup (bounded k) 0)
        exact mul_nonneg (bpos q a 0) (pow_nonneg (logpos 0) k)
      exact div_nonneg (mul_nonneg z (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
    · intro k
      have bnd : moment q a k ≤ C*k.factorial/η^k := ciSup_le (coefficientBound η0 h k)
      have f : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc
        _ ≤ (C*k.factorial/η^k)*t^k/k.factorial := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right bnd (pow_nonneg ht.le k)) f.le
        _ = C*(t^k/η^k) := by field_simp [f.ne',pow_ne_zero k η0.ne']
        _ = C*(t/η)^k := congrArg (C*·) (div_pow t η k).symm
  · intro half q _ a ha σ hσ h1
    let t := 1-σ
    have hp : 0<t := by dsimp [t];linarith
    obtain ⟨bd,series⟩ := half q a ha
    let term := fun k : ℕ => moment q a k*t^k/k.factorial
    have hh : Summable term := series t hp (by dsimp [t];linarith)
    have pos (k : ℕ) : 0≤term k := by
      have z : 0 ≤ moment q a k := (mul_nonneg (bpos q a 0) (pow_nonneg (logpos 0) k)).trans (le_ciSup (bd k) 0)
      exact div_nonneg (mul_nonneg z (pow_nonneg hp.le _)) (Nat.cast_nonneg _)
    refine ⟨∑' k, term k,tsum_nonneg pos,?_⟩
    have e : 1-t=σ := by dsimp [t];ring
    rw [← e]
    apply (envelope t _).mpr
    intro n
    have ee := (NormedSpace.expSeries_div_hasSum_exp (t*Real.log (x n))).mul_left (b q a n)
    rw [← Real.exp_eq_exp_ℝ] at ee
    rw [← ee.tsum_eq]
    apply Summable.tsum_le_tsum _ ee.summable hh
    intro k
    have le : coefficient q a k n ≤ moment q a k := le_ciSup (bd k) n
    have f : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
    have bb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (pow_nonneg hp.le k)) f.le
    change b q a n*((t*Real.log (x n))^k/k.factorial) ≤ _
    rw [mul_pow]
    convert bb using 1 <;> first | rfl | (dsimp [coefficient,b,x];ring)
