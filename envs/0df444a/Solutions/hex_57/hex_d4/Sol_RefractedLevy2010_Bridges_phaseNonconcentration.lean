-- Prove2me | solution 1 for RefractedLevy2010.Bridges.phaseNonconcentration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:20:18.624549+00:00
-- url     : https://prove2.me/submissions/fbbb629b-2f0d-48fc-8ac0-1a8b7ccf0baf

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (phase : ℝ → ℝ → ℝ) (amp : ℝ → ℝ → ℝ)
    (hp0 : ∀ t, phase t 0 = 0)
    (hpc : ∀ t, Continuous (phase t))
    (hpdiv : ∀ ξ > 0, Tendsto (fun t => phase t ξ) (𝓝[>] 0) atTop)
    (hChar : ∀ t ξ, 0 < t →
      (∫ ω, Real.cos (ξ * Y t ω) ∂P) = Real.exp (amp t ξ) * Real.cos (phase t ξ)) :
    ∀ C : ℝ, ¬ Tendsto (fun t => P {ω | |Y t ω| ≤ C}) (𝓝[>] 0) (𝓝 1) := by
  intro C hT
  let d : ℝ := 1 / (|C|+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hp3 : ENNReal.ofReal (3/4 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal (3/4 : ℝ) < P {ω | |Y t ω| ≤ C} :=
    hT.eventually (lt_mem_nhds hp3)
  have hphase : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.pi ≤ phase t d :=
    (tendsto_atTop.mp (hpdiv d hd)) Real.pi
  obtain ⟨t,ht,htp,ht0⟩ := (hbig.and (hphase.and self_mem_nhdsWithin)).exists
  have hpos : 0 < t := ht0
  obtain ⟨ξ,hξ,hpi⟩ : ∃ ξ ∈ Icc 0 d, phase t ξ = Real.pi := by
    have hI : Real.pi ∈ Icc (phase t 0) (phase t d) := by rw [hp0]; exact ⟨Real.pi_pos.le,htp⟩
    exact intermediate_value_Icc hd.le (hpc t).continuousOn hI
  let E : Set Ω := {ω | |Y t ω| ≤ C}
  have hE : MeasurableSet E := measurableSet_le (hY t).abs measurable_const
  have hE' : (3/4 : ℝ) < P.real E := by
    have H := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P E)).2 ht
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (3/4 : ℝ) by norm_num),measureReal_def] using H
  let g : Ω → ℝ := fun ω => Real.cos (ξ * Y t ω)
  let f : Ω → ℝ := fun ω => (3/2 : ℝ) * E.indicator (fun _ => (1 : ℝ)) ω - 1
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).mono
    ((measurable_const.mul (hY t)).cos.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by simpa [g,Real.norm_eq_abs] using Real.abs_cos_le_one (ξ * Y t ω))
  have hfi : Integrable f P :=
    ((integrable_const (1 : ℝ)).indicator hE |>.const_mul (3/2 : ℝ)).sub (integrable_const 1)
  have hfg (ω : Ω) : f ω ≤ g ω := by
    by_cases hω : ω ∈ E
    · have hω' : |Y t ω| ≤ C := hω
      have hbound : |ξ * Y t ω| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg hξ.1]
        refine (mul_le_mul hξ.2 (hω'.trans (le_abs_self C)) (abs_nonneg _) hd.le).trans ?_
        dsimp [d]
        have H : 0 < |C|+1 := by positivity
        rw [one_div,mul_comm,← div_eq_mul_inv]
        exact (div_le_one H).2 (by linarith)
      have hcos : (1/2 : ℝ) ≤ Real.cos (ξ*Y t ω) := by
        have hq : (ξ*Y t ω)^2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (ξ*Y t ω)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := ξ*Y t ω)]
      change (3/2 : ℝ) * E.indicator (fun _ => (1 : ℝ)) ω - 1 ≤ _
      rw [indicator_of_mem hω]
      dsimp [g]
      linarith
    · simpa [f,g,hω] using Real.neg_one_le_cos (ξ * Y t ω)
  have hmono := integral_mono hfi hgi hfg
  have hfI : (∫ ω, f ω ∂P) = (3/2 : ℝ)*P.real E-1 := by
    unfold f
    rw [integral_sub (((integrable_const (1 : ℝ)).indicator hE).const_mul _) (integrable_const _),
      integral_const_mul]
    change (3/2 : ℝ) * (∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P) - _ = _
    rw [integral_indicator_one hE]
    simp
  rw [hfI] at hmono
  change (3/2 : ℝ)*P.real E-1 ≤ ∫ ω, Real.cos (ξ*Y t ω) ∂P at hmono
  rw [hChar t ξ hpos,hpi,Real.cos_pi] at hmono
  have hExp := Real.exp_pos (amp t ξ)
  linarith
