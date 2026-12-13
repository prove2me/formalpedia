-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonMeshErrorVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:28.360621+00:00
-- url     : https://prove2.me/submissions/56d26f21-a253-47f1-8a7d-66c855c11244

import Mathlib
import Theorems.hex_13.hex_09.Thm_RefractedLevy2010_Bridges_poissonGridUnionBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i))
    (M : ℝ) (hM : 0 ≤ M)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (C i ω)) P ∧ (∫ ω, Real.exp (C i ω) ∂P) ≤ M)
    (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ∃ i < n^2*T+1, ε*(n:ℝ) ≤ C i ω}) atTop (𝓝 0) := by
  have hAt : Tendsto (fun n : ℕ => ε*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hE : Tendsto (fun n : ℕ => Real.exp (-(ε*(n:ℝ)))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hAt))
  have hQ : Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (-(ε*(n:ℝ)))) atTop (𝓝 0) := by
    have H := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hAt).div_const (ε^2)
    have H' (n : ℕ) : (ε*(n:ℝ))^2*Real.exp (-(ε*(n:ℝ)))/(ε^2) =
        (n:ℝ)^2*Real.exp (-(ε*(n:ℝ))) := by
      field_simp [hε.ne'] <;> ring
    simpa only [Function.comp_def,H',zero_div] using H
  have hB : Tendsto (fun n : ℕ => ((n^2*T+1:ℕ):ℝ)*M*Real.exp (-ε*(n:ℝ))) atTop (𝓝 0) := by
    have H := ((hQ.const_mul ((T:ℝ)*M)).add (hE.const_mul M))
    have H' (n : ℕ) : (T:ℝ)*M*((n:ℝ)^2*Real.exp (-(ε*(n:ℝ))))+M*Real.exp (-(ε*(n:ℝ))) =
        ((n^2*T+1:ℕ):ℝ)*M*Real.exp (-ε*(n:ℝ)) := by
      push_cast
      rw [neg_mul]
      ring
    simpa only [H',mul_zero,add_zero] using H
  have hBn : Tendsto (fun n : ℕ => ENNReal.ofReal (((n^2*T+1:ℕ):ℝ)*M*Real.exp (-ε*(n:ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBn
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  simpa only [neg_mul] using RefractedLevy2010.Bridges.poissonGridUnionBound P C hC M hM hExp (n^2*T+1) (ε*n)
