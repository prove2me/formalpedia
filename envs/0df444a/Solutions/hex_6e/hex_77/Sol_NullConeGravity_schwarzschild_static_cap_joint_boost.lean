-- Prove2me | solution 1 for NullConeGravity.schwarzschild_static_cap_joint_boost
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:22:27.753942+00:00
-- url     : https://prove2.me/submissions/f6f5bf3e-7bfb-4be0-aad9-0d314e1145a3

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Theorems.hex_73.hex_93.Thm_NullConeGravity_schwarzschild_round_collar_clock
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity GeneralRelativity.Schwarzschild Set
open scoped BigOperators

private theorem diagonal_entry (S : SchwarzschildSpacetime) (z : Fin 4 → ℝ) (i j : Fin 4) :
    S.toCoordinateMetric.g z i j =
      if i = j then
        if i = 0 then -(S.metricFn (z 1))
        else if i = 1 then (S.metricFn (z 1))⁻¹
        else if i = 2 then (z 1)^2
        else (z 1)^2 * Real.sin (z 2)^2
      else 0 := rfl

private theorem schwarzschild_pairing (S : SchwarzschildSpacetime) (z a b : Fin 4 → ℝ) :
    (∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j) =
      -(S.metricFn (z 1)) * a 0 * b 0 + (S.metricFn (z 1))⁻¹ * a 1 * b 1 +
        (z 1)^2 * a 2 * b 2 + ((z 1)^2 * Real.sin (z 2)^2) * a 3 * b 3 := by
  calc
    _ = ∑ i, S.toCoordinateMetric.g z i i * a i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [diagonal_entry, ite_mul]
    _ = _ := by
      rw [Fin.sum_univ_four]
      simp (disch := decide) [diagonal_entry]

/-- At each cut of the verified affine collar, compute the unique future unit normal
to the constant-time cap and its logarithmic joint boost in Eq. (A.18). -/
theorem solution (S : SchwarzschildSpacetime) (R ε t₀ θ φ : ℝ)
    (hM : 0 ≤ S.M) (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1)
    (hcap : 2 * S.M < ε * R) (hθ : Real.sin θ ≠ 0) :
    let r := fun s : ℝ => ε * R + s
    let u := fun v : ℝ => R * v - ε * R
    let tortoise := fun x : ℝ => x + 2 * S.M * Real.log (x - 2 * S.M)
    let x := fun s : ℝ => ![t₀ + tortoise (r s) - tortoise (ε * R), r s, θ, φ]
    let K := fun s : ℝ => ![(S.metricFn (r s))⁻¹, 1, 0, 0]
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j
    ∀ v ∈ Icc ε 1,
      let s := u v
      let F := S.metricFn (r s)
      let n : Fin 4 → ℝ := ![(Real.sqrt F)⁻¹, 0, 0, 0]
      x s ∈ S.toCoordinateMetric.domain ∧
      (0 < K s 0 ∧ F * K s 0 = 1 ∧ K s 1 = 1 ∧ g (x s) (K s) (K s) = 0) ∧
      (∀ a : Fin 4 → ℝ,
        (0 < a 0 ∧ g (x s) a a = -1 ∧ ∀ b : Fin 4 → ℝ, b 0 = 0 → g (x s) a b = 0)
          ↔ a = n) ∧
      (0 < -g (x s) n (K s) ∧ -g (x s) n (K s) = (Real.sqrt F)⁻¹ ∧
        Real.log (-g (x s) n (K s)) = -(Real.log F) / 2) := by
  intro r u tortoise x K g v hv s F n
  have clock := NullConeGravity.schwarzschild_round_collar_clock
    S R ε t₀ θ φ hM hR hε hε₁ hcap hθ
  have hchart : r s = R * v := clock.1 v
  obtain ⟨hdom, hKfuture, henergy, hradial, hnull, _⟩ := clock.2.1 v hv
  change x s ∈ S.toCoordinateMetric.domain at hdom
  change F * K s 0 = 1 at henergy
  have hr : 2 * S.M < r s := by
    rw [hchart]
    exact hcap.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hv.1 hR.le)
  have hrpos : 0 < r s := by linarith
  have hf : 0 < F := by
    change 0 < 1 - 2 * S.M / r s
    exact sub_pos.mpr ((div_lt_one hrpos).mpr hr)
  have hroot : 0 < Real.sqrt F := Real.sqrt_pos.2 hf
  have hpair (a b : Fin 4 → ℝ) :
      g (x s) a b =
        -F * a 0 * b 0 + F⁻¹ * a 1 * b 1 +
          (r s)^2 * a 2 * b 2 + ((r s)^2 * Real.sin θ ^ 2) * a 3 * b 3 :=
    schwarzschild_pairing S (x s) a b
  have hn0 : 0 < n 0 := inv_pos.mpr hroot
  have hscalar : F * ((Real.sqrt F)⁻¹)^2 = 1 := by
    calc
      _ = (Real.sqrt F * (Real.sqrt F)⁻¹)^2 := by rw [mul_pow, Real.sq_sqrt hf.le]
      _ = 1 := by simp [hroot.ne']
  have hnmetric : g (x s) n n = -1 := by
    rw [hpair]
    simp [n]
    linear_combination hscalar
  have hnorthogonal (b : Fin 4 → ℝ) (hb : b 0 = 0) : g (x s) n b = 0 := by
    rw [hpair]
    simp [n, hb]
  have hcontract : -g (x s) n (K s) = (Real.sqrt F)⁻¹ := by
    rw [hpair]
    simp [n]
    calc
      _ = (F * K s 0) * (Real.sqrt F)⁻¹ := by ring
      _ = _ := by rw [henergy, one_mul]
  refine ⟨hdom, ⟨hKfuture, henergy, hradial, hnull⟩, ?_,
    by rw [hcontract]; exact inv_pos.mpr hroot, hcontract, ?_⟩
  · intro a
    constructor
    · rintro ⟨ha0, haMetric, haOrthogonal⟩
      have ha1 : a 1 = 0 := by
        have h := haOrthogonal ![0, 1, 0, 0] (by simp)
        rw [hpair] at h
        simpa [hf.ne'] using h
      have ha2 : a 2 = 0 := by
        have h := haOrthogonal ![0, 0, 1, 0] (by simp)
        rw [hpair] at h
        simpa [hrpos.ne'] using h
      have ha3 : a 3 = 0 := by
        have h := haOrthogonal ![0, 0, 0, 1] (by simp)
        rw [hpair] at h
        simpa [hrpos.ne', hθ] using h
      have hsq : (a 0)^2 = ((Real.sqrt F)⁻¹)^2 := by
        rw [hpair] at haMetric
        simp [ha1, ha2, ha3] at haMetric
        apply mul_left_cancel₀ hf.ne'
        rw [hscalar]
        linear_combination haMetric
      have htime : a 0 = n 0 := by
        rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
        · exact h
        · change a 0 = -(n 0) at h
          linarith
      funext i
      fin_cases i <;> simp [n, htime, ha1, ha2, ha3]
    · rintro rfl
      exact ⟨hn0, hnmetric, hnorthogonal⟩
  · rw [hcontract, Real.log_inv, Real.log_sqrt hf.le]
    ring

#print axioms solution
