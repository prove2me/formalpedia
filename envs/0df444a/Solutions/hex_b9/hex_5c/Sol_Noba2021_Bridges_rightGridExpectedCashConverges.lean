-- Prove2me | solution 1 for Noba2021.Bridges.rightGridExpectedCashConverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:37:21.075393+00:00
-- url     : https://prove2.me/submissions/4929b588-0f72-4564-89de-7947417d3f36

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_dd.hex_96.Thm_Noba2021_Bridges_expectedRightGridCashBounds
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hI : ∀ t, Integrable (A t) P)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0≤A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) (hq : 0≤q) (T : ℝ≥0) :
    let V := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => A u ω) ∂P
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let GA (n : ℕ) := (∫ ω,A 0 ω ∂P)+
      ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
        (∫ ω,A (t n (i+1)) ω-A (t n i) ω ∂P)
    V<⊤ ∧ Tendsto GA atTop (𝓝 V.toReal) := by
  dsimp only
  let V := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
    ∂pathMeasure (fun u => A u ω) ∂P
  let δ (n : ℕ) := T/((n:ℝ≥0)+1)
  let t (n i : ℕ) := (i:ℝ≥0)*δ n
  let GA (n : ℕ) := (∫ ω,A 0 ω ∂P)+
    ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
      (∫ ω,A (t n (i+1)) ω-A (t n i) ω ∂P)
  have hE (n : ℕ) : t n (n+1)=T := by
    have H : ((n:ℝ≥0)+1)≠0 := by positivity
    unfold t δ
    push_cast
    field_simp [H]
  have h (n : ℕ) :
      V<⊤ ∧ Real.exp (-q*(δ n:ℝ))*V.toReal≤GA n ∧ GA n≤V.toReal := by
    have hMon : Monotone (t n) := fun i j hij =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (δ n).coe_nonneg
    have h₀ : t n 0=0 := by simp [t]
    have hS (i : ℕ) : (t n (i+1):ℝ)≤(t n i:ℝ)+(δ n:ℝ) := by
      change ((↑(i+1)*δ n : ℝ≥0):ℝ)≤_
      simp [t,add_mul]
    have H := Noba2021.Bridges.expectedRightGridCashBounds P A hI hA q (δ n:ℝ) hq
      (δ n).coe_nonneg (t n) hMon h₀ hS (n+1)
    dsimp only at H
    rw [hE n] at H
    exact H
  have hd : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
    simpa [δ,div_eq_mul_inv] using H
  refine ⟨(h 0).1,tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => (h n).2.1) (fun n => (h n).2.2)⟩
  have H := (Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul (-q))).mul_const V.toReal
  simpa only [mul_zero,Real.exp_zero,one_mul,Function.comp_def] using H
