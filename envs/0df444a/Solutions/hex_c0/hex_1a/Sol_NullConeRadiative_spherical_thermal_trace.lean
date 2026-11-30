-- Prove2me | solution 1 for NullConeRadiative.spherical_thermal_trace
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:33:09.451138+00:00
-- url     : https://prove2.me/submissions/a211c004-6568-4f15-825d-7d625843a3bc

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Theorems.hex_5a.hex_f2.Thm_NullConeRadiative_spherical_real_frequency_sublevels
import Theorems.hex_67.hex_6f.Thm_NullConeRadiative_heat_trace_of_cubic_count

open Real Filter Set
open scoped Topology

theorem solution :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    (∀ t > 0, Summable (b t)) ∧
      Tendsto (fun t : ℝ => t^3 * ∑' i, b t i) (𝓝[>] 0) (𝓝 (4*Real.pi^4/45)) := by
  classical
  intro Mode ω b
  obtain ⟨gap,S,mem,count⟩ := NullConeRadiative.spherical_real_frequency_sublevels
  obtain ⟨heat,limit⟩ := NullConeRadiative.heat_trace_of_cubic_count ω gap S mem count
  let H := fun t : ℝ => ∑' i, exp (-(t*ω i))
  let d := fun n : ℕ => (n:ℝ)+1
  have pos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hz : HasSum (fun n : ℕ => 1/(d n)^4) (π^4/90) := by
    simpa [d] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  let A := fun (t : ℝ) (n : ℕ) => H (d n*t)/d n
  have hpos (t : ℝ) : 0 ≤ H t := tsum_nonneg (fun i => (exp_pos _).le)
  have bound (t : ℝ) (ht : 0 < t) (n : ℕ) : t^3*A t n ≤ 1800/(d n)^4 := by
    have h : (d n*t)^3 * H (d n*t) ≤ 1800 := (heat _ (mul_pos (pos n) ht)).2
    dsimp only [A]
    apply (le_div_iff₀ (pow_pos (pos n) 4)).mpr
    calc
      _ = (d n*t)^3*H (d n*t) := by field_simp [(pos n).ne'] <;> ring
      _ ≤ _ := h
  have expansion (t : ℝ) (ht : 0 < t) :
      Summable (b t) ∧ (∑' i, b t i) = ∑' n, A t n := by
    let f := fun (n : ℕ) (i : Mode) => exp (-(d n*t*ω i))/d n
    have row (n : ℕ) : HasSum (f n) (A t n) := ((heat _ (mul_pos (pos n) ht)).1.hasSum).div_const _
    have col (i : Mode) : HasSum (fun n => f n i) (b t i) := by
      have hi : 0 < ω i := lt_of_lt_of_le zero_lt_one (gap i)
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=exp (-(t*ω i)))
        (by rw [abs_of_pos (exp_pos _),Real.exp_lt_one_iff]; exact neg_neg_of_pos (mul_pos ht hi))
      apply h.congr_fun
      intro n
      dsimp [f,d]
      rw [←Real.exp_nat_mul]
      push_cast
      congr 2 <;> ring
    have normsum : Summable (fun n => t^3*A t n) := by
      apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_pos ht _).le (div_nonneg (hpos _) (pos n).le)) (bound t ht)
      simpa only [←mul_div_assoc,mul_one] using hz.summable.mul_left 1800
    have sumA : Summable (A t) := by
      exact (summable_mul_left_iff (pow_ne_zero 3 ht.ne')).mp normsum
    have full : Summable (Function.uncurry f) := (summable_prod_of_nonneg (f:=Function.uncurry f)
      (fun z => div_nonneg (exp_pos _).le (pos z.1).le)).mpr
      ⟨fun n => (row n).summable,sumA.congr (fun n => (row n).tsum_eq.symm)⟩
    constructor
    · have h := full.prod_symm.prod
      change Summable (fun i : Mode => ∑' n, f n i) at h
      simpa only [(col _).tsum_eq] using h
    · simpa only [(row _).tsum_eq,(col _).tsum_eq] using full.tsum_comm
  refine ⟨fun t ht => (expansion t ht).1,?_⟩
  have positive_t : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have each (n : ℕ) : Tendsto (fun t => t^3*A t n) (𝓝[>] 0) (𝓝 (8/(d n)^4)) := by
    have scal : Tendsto (fun t : ℝ => d n*t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by
          have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using id0.const_mul (d n),
       positive_t.mono fun t ht => mul_pos (pos n) ht⟩
    have h := (limit.comp scal).div_const ((d n)^4)
    convert h using 1
    ext t; dsimp [Function.comp_def,A,H]; field_simp [(pos n).ne'] <;> ring
  have hlim := tendsto_tsum_of_dominated_convergence (f:=fun t n => t^3*A t n)
    (bound:=fun n => 1800/(d n)^4)
    (by simpa only [←mul_div_assoc,mul_one] using hz.summable.mul_left 1800) each
    (positive_t.mono fun t ht n => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_pos ht _).le (div_nonneg (hpos _) (pos n).le))]
      exact bound t ht n)
  have total : (∑' n, 8/(d n)^4) = 4*π^4/45 := by
    have h := (hz.mul_left 8).tsum_eq
    simp only [←mul_div_assoc,mul_one] at h
    rw [h]; ring
  rw [total] at hlim
  apply hlim.congr'
  filter_upwards [positive_t] with t ht
  rw [tsum_mul_left,(expansion t ht).2]
