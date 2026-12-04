-- Prove2me | solution 1 for MeanVarASD.AFSD.lower_bound_A
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:06:03.869144+00:00
-- url     : https://prove2.me/submissions/6971d7b0-9fca-497d-8508-e2f968f24130

import Mathlib
import Definitions.hex_d9.hex_63.Def_MeanVarASD_AFSD_Defs

open MeanVarASD.AFSD MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (γ δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Integrable (fun ω => uL γ δ (Y ω)) P ∧
      Aval γ δ (∫ ω, Y ω ∂P) (Real.sqrt (variance Y P)) ≤ ∫ ω, uL γ δ (Y ω) ∂P := by
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hZ : MemLp (fun ω => δ - Y ω) 2 P := (memLp_const δ).sub hY
  have hW : MemLp (fun ω => |δ - Y ω|) 2 P := hZ.abs
  have hWi : Integrable (fun ω => |δ - Y ω|) P := hW.integrable one_le_two
  have hpt : ∀ ω, uL γ δ (Y ω) =
      γ * (Y ω - δ) - (1 - γ) / 2 * ((δ - Y ω) + |δ - Y ω|) := by
    intro ω
    unfold uL
    rcases le_total (δ - Y ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hfun : (fun ω => uL γ δ (Y ω)) =
      fun ω => γ * (Y ω - δ) - (1 - γ) / 2 * ((δ - Y ω) + |δ - Y ω|) := funext hpt
  have hInt1 : Integrable (fun ω => Y ω - δ) P := hYi.sub (integrable_const δ)
  have hInt2 : Integrable (fun ω => δ - Y ω) P := (integrable_const δ).sub hYi
  have hInt : Integrable
      (fun ω => γ * (Y ω - δ) - (1 - γ) / 2 * ((δ - Y ω) + |δ - Y ω|)) P :=
    (hInt1.const_mul γ).sub ((hInt2.add hWi).const_mul _)
  refine ⟨hfun ▸ hInt, ?_⟩
  have hS : Integrable (fun ω => (δ - Y ω) + |δ - Y ω|) P := hInt2.add hWi
  have hI : ∫ ω, γ * (Y ω - δ) - (1 - γ) / 2 * ((δ - Y ω) + |δ - Y ω|) ∂P =
      γ * ((∫ ω, Y ω ∂P) - δ) - (1 - γ) / 2 * ((δ - ∫ ω, Y ω ∂P) + ∫ ω, |δ - Y ω| ∂P) := by
    rw [integral_sub (hInt1.const_mul γ) (hS.const_mul _), integral_const_mul,
      integral_const_mul, integral_add hInt2 hWi, integral_sub hYi (integrable_const δ),
      integral_sub (integrable_const δ) hYi]
    simp
  rw [hfun, hI]
  set μ := ∫ ω, Y ω ∂P
  set e := ∫ ω, |δ - Y ω| ∂P
  have hvW := variance_nonneg (fun ω => |δ - Y ω|) P
  rw [variance_eq_sub hW] at hvW
  have hvY := variance_eq_sub hY
  have hsq : P[(fun ω => |δ - Y ω|) ^ 2] = δ ^ 2 - 2 * δ * μ + P[Y ^ 2] := by
    have h1 : ((fun ω => |δ - Y ω|) ^ 2) = fun ω => δ ^ 2 - 2 * δ * Y ω + (Y ^ 2) ω := by
      funext ω; simp [sq_abs]; ring
    have hY2 : Integrable (Y ^ 2) P := hY.integrable_sq
    have hInta : Integrable (fun ω => δ ^ 2 - 2 * δ * Y ω) P :=
      (integrable_const _).sub (hYi.const_mul _)
    rw [h1]
    show ∫ ω, (δ ^ 2 - 2 * δ * Y ω + (Y ^ 2) ω) ∂P = _
    rw [integral_add hInta hY2, integral_sub (integrable_const _) (hYi.const_mul _),
      integral_const_mul]
    simp [μ]
  have hvar0 : 0 ≤ variance Y P := variance_nonneg Y P
  have hkey : e ≤ Real.sqrt (Real.sqrt (variance Y P) ^ 2 + (μ - δ) ^ 2) := by
    rw [Real.sq_sqrt hvar0]
    apply Real.le_sqrt_of_sq_le
    rw [hvY]
    nlinarith [hvW, hsq]
  unfold Aval
  have : 0 ≤ 1 - γ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hkey this]
