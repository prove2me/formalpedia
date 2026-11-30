-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_tilt_divergence_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:44:05.764304+00:00
-- url     : https://prove2.me/submissions/f72217f8-5ad6-412f-bf4c-4d10dbc60d3b

import Mathlib

open Filter Topology

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax) :
    Filter.Tendsto (fun β : ℝ => ∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) *
        Real.log ((q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) / q j))
      Filter.atTop
      (nhds (-Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j))) := by
  set b := v jmax with hb
  set w : Fin n → ℝ := fun j => v j - b with hw
  have hwle : ∀ j, w j ≤ 0 := fun j => by simp only [hw]; linarith [hmax j]
  set Qs := ∑ j ∈ Finset.univ.filter (fun j => v j = b), q j with hQs
  have hQpos : 0 < Qs := Finset.sum_pos (fun j _ => hqpos j) ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  set A : Fin n → ℝ → ℝ := fun j β => q j * Real.exp (β * w j) with hA
  set Y : ℝ → ℝ := fun β => ∑ j, A j β with hY
  set N : ℝ → ℝ := fun β => ∑ j, q j * w j * (β * Real.exp (β * w j)) with hN
  have hYpos : ∀ β, 0 < Y β := fun β =>
    Finset.sum_pos (fun j _ => mul_pos (hqpos j) (Real.exp_pos _)) ⟨jmax, Finset.mem_univ _⟩
  -- identity
  have hid : ∀ β, (∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) *
        Real.log ((q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) / q j)) =
      N β / Y β - Real.log (Y β) := by
    intro β
    have hev : ∀ j, Real.exp (β * v j) = Real.exp (β * b) * Real.exp (β * w j) := fun j => by
      rw [← Real.exp_add]; congr 1; simp only [hw]; ring
    have hZ : ∑ k, q k * Real.exp (β * v k) = Real.exp (β * b) * Y β := by
      simp only [hY, hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hev k]; ring
    have hp : ∀ j, q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k) = A j β / Y β :=
      fun j => by
        rw [hZ, hev j]; simp only [hA]
        field_simp [(Real.exp_pos (β * b)).ne', (hYpos β).ne']
    have hl : ∀ j, Real.log (A j β / Y β / q j) = β * w j - Real.log (Y β) := fun j => by
      have : A j β / Y β / q j = Real.exp (β * w j) / Y β := by
        simp only [hA]; field_simp [(hqpos j).ne']
      rw [this, Real.log_div (Real.exp_pos _).ne' (hYpos β).ne', Real.log_exp]
    simp only [hp, hl, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ j, A j β / Y β * Real.log (Y β) = Real.log (Y β) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, div_self (hYpos β).ne', one_mul]
    rw [h1, hN, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [hA]; ring
  simp only [hid]
  -- limits of A j
  have hAlim : ∀ j, Tendsto (A j) atTop (𝓝 (if v j = b then q j else 0)) := by
    intro j
    split_ifs with h
    · have : A j = fun _ => q j := by
        funext β; simp only [hA, hw, h, sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [this]; exact tendsto_const_nhds
    · have hneg : w j < 0 := lt_of_le_of_ne (hwle j) (by simp only [hw]; intro h'; apply h; linarith)
      have : Tendsto (fun β : ℝ => Real.exp (β * w j)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
      simpa [hA] using this.const_mul (q j)
  have hYlim : Tendsto Y atTop (𝓝 Qs) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => hAlim j
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at this
    simpa [hY, hQs] using this
  have hBlim : ∀ j, Tendsto (fun β : ℝ => q j * w j * (β * Real.exp (β * w j))) atTop (𝓝 0) := by
    intro j
    rcases eq_or_lt_of_le (hwle j) with h | hneg
    · simp only [h, mul_zero, zero_mul]; exact tendsto_const_nhds
    · have hc : 0 < -w j := by linarith
      have h1 : Tendsto (fun β : ℝ => (-w j) * β) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_id
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
      have h3 : (fun β : ℝ => q j * w j * (β * Real.exp (β * w j))) =
          fun β => (-(q j)) * (((fun x : ℝ => x ^ 1 * Real.exp (-x)) ∘ fun β => (-w j) * β) β) := by
        funext β; simp only [Function.comp, pow_one]
        have : -(-w j * β) = β * w j := by ring
        rw [this]; ring
      rw [h3]; simpa using h2.const_mul (-(q j))
  have hNlim : Tendsto N atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => hBlim j
    simpa [hN] using this
  have := (hNlim.div hYlim hQpos.ne').sub (hYlim.log hQpos.ne')
  simpa using this
