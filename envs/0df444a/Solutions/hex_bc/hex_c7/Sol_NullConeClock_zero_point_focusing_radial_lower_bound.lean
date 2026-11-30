-- Prove2me | solution 1 for NullConeClock.zero_point_focusing_radial_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:07:59.651945+00:00
-- url     : https://prove2.me/submissions/d000f444-3dc3-4d65-a8bc-8c9b188c7dcc

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Finset

-- BEGIN SOLUTION HELPERS
private theorem midpoint_log {e l : ℝ} (he : 0 < e) (hl : 0 < l) (N : ℕ) :
    Real.log ((e + (N:ℝ)*l)/e) ≤
      ((1+l/(2*e))*l^2) * ∑ i ∈ range N, 1/((e+((i:ℝ)+1/2)*l)*l) := by
  let a (i : ℕ) := e+(i:ℝ)*l
  have lower (i : ℕ) : e ≤ a i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hl.le)
  have pos (i : ℕ) : 0 < a i := he.trans_le (lower i)
  have succ (i : ℕ) : a (i+1) = a i+l := by simp [a]; ring
  have step (i : ℕ) : Real.log (a (i+1)) - Real.log (a i) ≤
      ((1+l/(2*e))*l^2) * (1/((e+((i:ℝ)+1/2)*l)*l)) := by
    have hratio : 0 ≤ l/(2*e) := by positivity
    have mpos : 0 < a i+l/2 := by linarith [pos i]
    have adjust : a i+l/2 ≤ (1+l/(2*e))*(a i) := by
      have base : l/(2*e)*e = l/2 := by field_simp [he.ne']
      nlinarith [mul_le_mul_of_nonneg_left (lower i) hratio]
    calc
      _ = Real.log (a (i+1)/a i) := (Real.log_div (pos _).ne' (pos _).ne').symm
      _ ≤ a (i+1)/a i - 1 := Real.log_le_sub_one_of_pos (div_pos (pos _) (pos _))
      _ = l/a i := by rw [succ]; field_simp [(pos i).ne']; ring
      _ ≤ ((1+l/(2*e))*l)/(a i+l/2) := by
        apply (div_le_div_iff₀ (pos i) mpos).mpr
        nlinarith [mul_le_mul_of_nonneg_left adjust hl.le]
      _ = _ := by
        have mid : e+((i:ℝ)+1/2)*l = a i+l/2 := by dsimp [a]; ring
        rw [mid]
        field_simp [he.ne',hl.ne',mpos.ne']
        <;> ring
  have telescope (n : ℕ) : (∑ i ∈ range n, (Real.log (a (i+1)) - Real.log (a i))) =
      Real.log (a n)-Real.log (a 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have total := sum_le_sum (s := range N) (fun i _ => step i)
  rw [telescope, ← mul_sum] at total
  simpa [a,Real.log_div (pos N).ne' he.ne'] using total

theorem solution (ε v ℏ κ p : ℝ) (hε : 0 < ε) (hv : ε < v)
    (hℏ : 0 < ℏ) (hκ : 0 < κ) (hp : 0 < p) (N : ℕ) (hN : 0 < N)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (bracket gram : ℕ → ℝ) (Q : ℝ) :
    let l := (v-ε)/(N:ℝ)
    let m := fun i : ℕ => ε + ((i:ℝ)+1/2)*l
    (∀ i ∈ range N, 0 < gram i) →
    (∀ i ∈ range N, (Real.pi/(8*κ))*(m i)^2*(1-ρ) ≤ |bracket i|) →
    (∀ i ∈ range N, gram i ≤ (Real.sqrt 10/32)*(m i)^3*l*(1+ρ)) →
    p * (∑ i ∈ range N, ℏ*|bracket i|/(4*gram i)) ≤ Q →
    p * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) * ((1-ρ)/(1+ρ)) *
        Real.log (v/ε) / ((1+l/(2*ε))*l^2) ≤ Q := by
  intro l m gram_pos hB hG bessel
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < l := div_pos (sub_pos.mpr hv) hn
  have hm (i : ℕ) : 0 < m i := by dsimp [m]; positivity
  let K := ((Real.pi/Real.sqrt 10)*(ℏ/κ))*((1-ρ)/(1+ρ))
  have hpK : 0 ≤ K := by dsimp [K]; positivity
  have cell (i : ℕ) (hi : i ∈ range N) : K*(1/(m i*l)) ≤ ℏ*|bracket i|/(4*gram i) := by
    have gp := gram_pos i hi
    have sqrtpos : 0 < Real.sqrt 10 := by positivity
    calc
      _ = (ℏ*((Real.pi/(8*κ))*(m i)^2*(1-ρ))) /
            (4*((Real.sqrt 10/32)*(m i)^3*l*(1+ρ))) := by
              dsimp [K]; field_simp [hκ.ne',sqrtpos.ne',(hm i).ne',hl.ne',show 1+ρ ≠ 0 by linarith]
              <;> ring
      _ ≤ _ := by
        apply div_le_div₀
        · positivity
        · exact mul_le_mul_of_nonneg_left (hB i hi) hℏ.le
        · positivity
        · exact mul_le_mul_of_nonneg_left (hG i hi) (by norm_num)
  have total := sum_le_sum cell
  rw [← mul_sum] at total
  have hlog := midpoint_log hε hl N
  have last : ε+(N:ℝ)*l = v := by dsimp [l]; field_simp; ring
  rw [last] at hlog
  have scale : 0 < (1+l/(2*ε))*l^2 := by positivity
  have hcut : Real.log (v/ε)/((1+l/(2*ε))*l^2) ≤ ∑ i ∈ range N, 1/(m i*l) := by
    apply (div_le_iff₀ scale).mpr
    simpa only [m,mul_comm ((1+l/(2*ε))*l^2)] using hlog
  calc
    _ = p * (K*(Real.log (v/ε)/((1+l/(2*ε))*l^2))) := by dsimp [K]; ring
    _ ≤ p * (K*(∑ i ∈ range N, 1/(m i*l))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut hpK) hp.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left total hp.le).trans bessel
