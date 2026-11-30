-- Prove2me | solution 1 for GRH.reduced_moebius_harmonic_square_correction_variation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:27:51.237946+00:00
-- url     : https://prove2.me/submissions/36d7bd61-bc45-4ec3-b123-3d3e2ba5c276

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

private theorem harmonicUnit (q : ℕ) [NeZero q] (u : ℕ) :
    |GRH.reducedMoebiusHarmonic q u| ≤ 1 := by
  have h : Ioc 0 u = Icc 1 u := by ext n; simp; omega
  simpa only [GRH.reducedMoebiusHarmonic,h,ZMod.isUnit_iff_coprime] using
    Helfgott.coprime_mobius_reciprocal_le_one q u

private theorem harmonicStep (q : ℕ) [NeZero q] (u : ℕ) :
    |((u:ℝ)+1)*GRH.reducedMoebiusHarmonic q (u+1) -
      (u:ℝ)*GRH.reducedMoebiusHarmonic q u| ≤ 2 := by
  let c : ℝ := if IsUnit ((u+1:ℕ) : ZMod q) then (ArithmeticFunction.moebius (u+1):ℝ) else 0
  have hc : |c| ≤ 1 := by
    dsimp only [c]
    split_ifs
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=u+1))
    · simp
  have h : GRH.reducedMoebiusHarmonic q (u+1) =
      GRH.reducedMoebiusHarmonic q u + c/((u:ℝ)+1) := by
    unfold GRH.reducedMoebiusHarmonic
    rw [sum_Ioc_succ_top (Nat.zero_le u)]
    by_cases hunit : IsUnit ((u:ZMod q)+1) <;> simp [c,hunit]
  have hu : (u:ℝ)+1 ≠ 0 := by positivity
  calc
    _ = |GRH.reducedMoebiusHarmonic q u+c| := by rw [h];congr 1;field_simp;ring
    _ ≤ |GRH.reducedMoebiusHarmonic q u|+|c| := abs_add_le _ _
    _ ≤ 2 := by linarith only [harmonicUnit q u,hc]

theorem solution (q : ℕ) [NeZero q] (s t : ℕ) (hst : s ≤ t) :
    |(t:ℝ)*GRH.reducedMoebiusHarmonic q t - (s:ℝ)*GRH.reducedMoebiusHarmonic q s| ≤
      2*((t:ℝ)-s) ∧
    |((t:ℝ)*GRH.reducedMoebiusHarmonic q t)^2 -
      ((s:ℝ)*GRH.reducedMoebiusHarmonic q s)^2| ≤ 2*((t:ℝ)^2-(s:ℝ)^2) := by
  let A := fun u : ℕ => (u:ℝ)*GRH.reducedMoebiusHarmonic q u
  have inc : ∀ u : ℕ, s ≤ u → |A u-A s| ≤ 2*((u:ℝ)-s) := by
    intro u hsu
    induction u, hsu using Nat.le_induction with
    | base => simp
    | succ u _ ih =>
      have h := harmonicStep q u
      change |((u:ℝ)+1)*GRH.reducedMoebiusHarmonic q (u+1) - _| ≤ 2 at h
      have hstep : |A (u+1)-A u| ≤ 2 := by simpa only [A,Nat.cast_add,Nat.cast_one] using h
      have tri := abs_sub_le (A (u+1)) (A u) (A s)
      push_cast
      linarith only [tri,hstep,ih]
  have hA (u : ℕ) : |A u| ≤ (u:ℝ) := by
    simpa only [A,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u),mul_one] using
      mul_le_mul_of_nonneg_left (harmonicUnit q u) (Nat.cast_nonneg (α:=ℝ) u)
  refine ⟨inc t hst,?_⟩
  change |(A t)^2-(A s)^2| ≤ _
  have hadd := (abs_add_le (A t) (A s)).trans (add_le_add (hA t) (hA s))
  calc
    _ = |A t-A s| * |A t+A s| := by rw [← abs_mul];congr 1;ring
    _ ≤ (2*((t:ℝ)-s))*((t:ℝ)+s) :=
      mul_le_mul (inc t hst) hadd (abs_nonneg _) (by exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hst)))
    _ = _ := by ring
